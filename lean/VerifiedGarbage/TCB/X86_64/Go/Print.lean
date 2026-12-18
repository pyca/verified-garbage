module

public import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-!
# Go (Plan 9) assembly printer for the x86-64 model

**Trusted.** Prints the x86-64 model's code for Go's assembler on
`GOARCH=amd64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/x86`), as Go's instructions,
which the assembler encodes: each straight-line instruction of the model as
Go's instruction of the same operation on the same operands
(`Instr.goAsm`), so that the code reads as Go's own assembly does. Among
them is what the assembler and linker must see:

* the frames: `push` and `pop` as `PUSHQ` and `POPQ`, and `subRsp` and
  `addRsp` as `ADJSP` (`subRsp`'s probe after it: "Probes" in
  `TCB/X86_64/Print.lean`), which the assembler records in the function's
  stack-pointer table (`pcsp`), so that Go's tracebacks unwind through the
  function and the linker's `NOSPLIT` check adds up the stack of every chain
  of calls from a stub (`TCB/X86_64/Go/Target.lean`);
* the branches (`JEQ`, `JNE`, `JCS`, `JCC`, `JMP`) to Go labels, local to
  their `TEXT` (`L20`, … for the structured code's `20:`, …,
  `TCB/Print.lean`), and the call (`CALL name<>(SB)`) of a file-local
  function, which the assembler and linker lay out;
* the address of a table of constants (`leaSym`), `LEAQ name<>(SB), reg`, of
  a file-local symbol, which `-dynlink` does not route through `R15` and the
  GOT (`TCB/X86_64/Go/Target.lean`);
* a call through a register (`callr`), `CALL R11` (`callGo`), so that
  `-spectre=ret` can make it a retpoline;
* the return, `RET`.

## Go's syntax

What "A Quick Guide to Go's Assembler" and `cmd/internal/obj/x86` say of
it, which `Instr.goAsm` follows:

* the operands are in the opposite order of Intel's, the destination last
  (`MOVQ BX, AX` is `mov rax, rbx`; `VPSUBQ Y3, Y2, Y1` is
  `vpsubq ymm1, ymm2, ymm3`), an immediate (`$n`) first; but `CMPQ` and
  `CMPL`, whose operands are in Intel's order (`CMPQ AX, BX` is
  `cmp rax, rbx`, whose flags are those of `rax - rbx`);
* the size of a general-purpose instruction is a suffix of its mnemonic,
  `B`, `W`, `L` or `Q` (8, 16, 32 or 64 bits), and a register has one name
  at every size (`AX` is `rax`, `eax` and `ax`), but its low byte (`AL`,
  `SIB`, `R8B`);
* a memory operand is `disp(base)(index*scale)`, `SP` without a symbol
  being the hardware stack pointer;
* an SSE instruction has Go's own mnemonic where Go named it before Intel
  (`PADDL` for `paddd`, `MOVOU` for `movdqu`: `XBinOp.go`, `XShiftOp.go` in `TCB/X86_64/Print.lean`),
  and a VEX or EVEX one Intel's, in capitals (`vpaddq` is `VPADDQ`);
* an AVX-512 instruction writes its opmask before the destination
  (`VMOVDQU64.Z 0(DI), K1, Z0` is `vmovdqu64 zmm0 {k1}{z}, [rdi]`), with
  `.Z` for zeroing-masking and `.BCST` for a broadcast memory operand
  (`{1to8}`).

Go's assembler may encode an instruction with other bytes than the model's
encoder (`Encode.lean`) does, and then does so as Intel's manual allows for
the same instruction: a shorter form (`mov eax, 31` for a `mov rax, 31`
whose value is below 2³², which zero-extends to the same value), the other
of two forms of one instruction (`vmovdqa`'s `6F` and `7F`), VEX where the
model's is EVEX between registers 0–15 (as `Print.lean`'s `EOp.form` says
assemblers may), or a commutative instruction's sources in the order they
are written.

The printer is partial, and the emitter refuses code with an instruction it
refuses (`Printer.unencodable`): what the System V printer refuses, an
instruction Go's assembler does not have (`vsha512rnds2`, `vsha512msg1`,
`vsha512msg2`) or an operand it does not take (`K0` as an opmask, `SPB` as
`MOVB`'s source), a call through memory (`callm`), since `-spectre=ret`
refuses `CALL mem` (`cmd/internal/obj/x86/asm6.go`), and a frame whose size
is in a register (`allocDyn`, `freeDyn`), whose stack the assembler's
stack-pointer table and the linker's `NOSPLIT` check need as a constant.
-/

@[expose] public section

namespace VG.X86_64

/-- Go's name of a general-purpose register, at every size. -/
def Reg.go : Reg → String
  | .rax => "AX" | .rcx => "CX" | .rdx => "DX" | .rbx => "BX"
  | .rsp => "SP" | .rbp => "BP" | .rsi => "SI" | .rdi => "DI"
  | .r8 => "R8" | .r9 => "R9" | .r10 => "R10" | .r11 => "R11"
  | .r12 => "R12" | .r13 => "R13" | .r14 => "R14" | .r15 => "R15"

/-- Go's name of the low byte of a register (`Reg.name8`). -/
def Reg.go8 : Reg → String
  | .rax => "AL" | .rcx => "CL" | .rdx => "DL" | .rbx => "BL"
  | .rsp => "SPB" | .rbp => "BPB" | .rsi => "SIB" | .rdi => "DIB"
  | .r8 => "R8B" | .r9 => "R9B" | .r10 => "R10B" | .r11 => "R11B"
  | .r12 => "R12B" | .r13 => "R13B" | .r14 => "R14B" | .r15 => "R15B"

/-- `disp(base)(index*scale)`. -/
def MemOp.go (m : MemOp) : String :=
  (if m.disp = 0 then "" else toString m.disp) ++ s!"({m.base.go})" ++
    match m.index with
    | none => ""
    | some i => s!"({i.go}*{m.scale})"

/-- Go's name of an `X`, `Y` or `Z` register: the letter and the register's number. -/
def Vw.go : Vw → String
  | .xmm => "X" | .ymm => "Y" | .zmm => "Z"

/-- Go's name of an opmask register, `K<n>`. -/
def KReg.go (k : KReg) : String := s!"K{Enc.kNum k}"

/-- An operand of an instruction, in Go's assembler's syntax (the Intel text is
`Opd.arm`, in `TCB/X86_64/Print.lean`). -/
def Opd.go : Opd → String
  | .gpr .b r => r.go8
  | .gpr _ r => r.go
  | .cl => "CX"
  | .vec w n => s!"{w.go}{n}"
  | .kreg k => k.go
  | .imm v => s!"${v}"
  | .count v => s!"${v.toInt}"
  | .mem _ m => m.go
  | .bcst _ m _ => m.go
  | .masked _ k d => s!"{k.go}, {d.go}"
  | .raw _ go => go

/-- The Go text of a form, or `none` for one Go's assembler does not have
(`Form.goName`). Its operands are in the order `Form.goOrd` gives. -/
def Form.go (f : Form) : Option String := do
  let name ← f.goName
  let ops := match f.goOrd with
    | none => f.ops.reverse
    | some is => is.filterMap fun i => f.ops[i]?
  pure (match ops with
    | [] => name
    | _ => name ++ " " ++ ", ".intercalate (ops.map Opd.go))

/-- Each instruction of the text of `i` (`Instr.asm`) as Go's instruction, in
order (see the module docs); `none` for an instruction Go's assembler does not
have, and for a frame's and a call's, which `frameGo` and `callGo` print. -/
def Instr.goAsm (i : Instr) : Option (List String) :=
  match i with
  | .subRsp _ | .addRsp _ | .allocDyn .. | .freeDyn => none
  | _ => i.forms.mapM Form.go

end VG.X86_64

namespace VG.X86_64Go

open VG.X86_64


/-- The probe after `ADJSP` (`probeAsm`, "Probes" in `TCB/X86_64/Print.lean`). -/
def probeGo : String := "TESTB $0, (SP)"

/-- The Go instructions of a frame's push or pop, which the assembler must
see (see the module docs), one for each instruction of its text
(`Instr.asm`); `none` for every other instruction. -/
def frameGo : Instr → Option (List String)
  | .push rs => some (rs.map fun r => s!"PUSHQ {r.go}")
  | .pop r k => some (List.replicate k s!"POPQ {r.go}")
  | .subRsp bytes => some <| (frameSteps probeStep bytes).flatMap fun b =>
    [s!"ADJSP ${b}", probeGo]
  | .addRsp bytes => some [s!"ADJSP $-{bytes}"]
  | _ => none

/-- `CALL reg` for a call through a register (see the module docs), else `none`. -/
def callGo : Instr → Option (List String)
  | .callr r => some [s!"CALL {r.go}"]
  | _ => none

/-- The lines of an instruction: each instruction of its text as Go's
(`frameGo`, `callGo`, `Instr.goAsm`), a `Line.code` with the bytes of the
model's encoding (`Instr.encode`), which the emitter does not write. An
instruction with no encoding, or that Go's assembler does not have, is its
text, which the emitter refuses (`unencodable`), but `leaSym`, which
`symLines` prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i.encode, frameGo i <|> callGo i <|> i.goAsm with
  | some bs, some gs =>
    if gs.length == bs.length then (gs.zip bs).map fun (g, b) => .code g b else i.asm.map .text
  | _, _ => i.asm.map .text

/-- The Go label of the structured code's label `n` (`labelNum`), and of
references to it (`nf`, `nb`): `Ln`. -/
def goLabel (ref : String) : String :=
  "L" ++ ((ref.dropEndWhile fun c => c == 'f' || c == 'b' || c == ':').toString)

/-- Go's name of a conditional branch. -/
def Cond.go : Cond → String
  | .e => "JEQ" | .ne => "JNE" | .b => "JCS" | .ae => "JCC"

def printer : Printer isa where
  instr := Instr.goCode
  branch c l := [.text s!"{Cond.go c} {goLabel l}"]
  jump l := s!"JMP {goLabel l}"
  ret := [.code "RET" retBytes]
  call := "CALL"
  -- The address of a file-local symbol: `LEAQ <name><>(SB), <reg>`, which the
  -- emitter writes from the register's name and the symbol.
  symLines
    | .leaSym d name => some [.sym d.go .bare name]
    | _ => none
  tables := X86_64.printer.tables
  -- Go aligns the function with `PCALIGN` at its start, which the emitter writes.
  funcAlign := []
  mcdt := Instr.mcdt
  mcdtGuard := Instr.mcdtGuard
  unencodable i := X86_64.printer.unencodable i <|>
    match i with
    | .leaSym .. => none
    | .allocDyn .. | .freeDyn => some "its frame's size is in a register, which Go's assembler \
        cannot record in the function's stack-pointer table (pcsp), nor its linker add up in \
        the NOSPLIT check; take a frame of a fixed size"
    | .callm _ => some "it calls through memory, which Go's -spectre=ret cannot make a retpoline \
        (cmd/internal/obj/x86/asm6.go: non-retpoline-compatible); load the address into a \
        register and call that"
    | _ => (Instr.goCode i).findSome? fun
      | .text t => some s!"the Go printer cannot write `{t}`"
      | _ => none

/-- What the emitter needs of the target (`Emitter`): the System V one's, but
its printer. The Rust `cfg` and ABI string are not used: the Go emitter
(`TCB/Go.lean`) writes Go. -/
def emitter : Emitter isa := { X86_64.emitter with printer := printer }

end VG.X86_64Go
