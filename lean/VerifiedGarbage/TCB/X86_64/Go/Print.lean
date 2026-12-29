module

public import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbage.TCB.X86_64.Go.Target

/-!
# Go (Plan 9) assembly printer for the x86-64 model

**Trusted.** Prints the x86-64 model's code for Go's assembler on
`GOARCH=amd64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/x86`), as Go's instructions,
which the assembler encodes: each straight-line instruction of the text the
System V printer gives (`Instr.ins`, `TCB/X86_64/Print.lean`), the same
mnemonic on the same operands, in Go's syntax (`Ins.go`), so that the code
reads as Go's own assembly does, and the two printers print the operands of
one table. Among them is what the assembler and linker must see:

* the frames: `push` and `pop` as `PUSHQ` and `POPQ`, and `subRsp` and
  `addRsp` as `ADJSP`, without the probe the System V printer writes after
  `subRsp` ("Probes" in `TCB/X86_64/Print.lean`), which a goroutine's stack
  has no use for ("The stack" in `TCB/Go.lean`) and which changes nothing the
  model has (the flags `subRsp` leaves are undefined); the assembler records
  each in the function's stack-pointer table (`pcsp`), so that Go's tracebacks unwind through the
  function and the linker's `NOSPLIT` check adds up the stack of every chain
  of calls from a stub (`TCB/X86_64/Go/Target.lean`);
* the branches (`JEQ`, `JNE`, `JCS`, `JCC`, …: `Cond.go`; `JMP`) to Go labels, local to
  their `TEXT` (`L20`, … for the structured code's `20:`, …,
  `TCB/Print.lean`), and the call (`CALL name<>(SB)`) of a file-local
  function, which the assembler and linker lay out;
* the address of a table of constants (`leaSym`), `LEAQ name<>(SB), reg`, of
  a file-local symbol, which `-dynlink` does not route through `R15` and the
  GOT (`TCB/X86_64/Go/Target.lean`);
* a call through a register (`callr`), `CALL R11`, so that `-spectre=ret`
  can make it a retpoline;
* the return, `RET`.

An instruction Go's assembler does not have (`vsha512rnds2`, `vsha512msg1`,
`vsha512msg2`: `goMissing`), or whose operands it does not take (`K0` as an
opmask, `SPB` as `MOVB`'s source), is the bytes of its machine code
(`TCB/X86_64/Encode.lean`), `BYTE $<byte>; …`, which the assembler only
copies, followed by a comment with the instruction's text.

## Go's syntax

What "A Quick Guide to Go's Assembler" and `cmd/internal/obj/x86` say of
it, which `Ins.go` follows:

* the operands are in the opposite order of Intel's, the destination last
  (`MOVQ BX, AX` is `mov rax, rbx`; `VPSUBQ Y3, Y2, Y1` is
  `vpsubq ymm1, ymm2, ymm3`), an immediate (`$n`), Intel's last, first; but
  `CMPQ`, `CMPL`, `CMPW` and `CMPB`, whose operands are in Intel's order (`CMPQ AX, BX` is
  `cmp rax, rbx`, whose flags are those of `rax - rbx`);
* the size of a general-purpose instruction is a suffix of its mnemonic,
  `B`, `W`, `L` or `Q` (8, 16, 32 or 64 bits: `Ins.size`), and a register
  has one name at every size (`AX` is `rax`, `eax` and `ax`), but its low
  byte (`AL`, `SIB`, `R8B`);
* a memory operand is `disp(base)(index*scale)`, `SP` without a symbol
  being the hardware stack pointer;
* an SSE instruction has Go's own mnemonic where Go named it before Intel
  (`PADDL` for `paddd`, `MOVOU` for `movdqu`: `goRenames`), and a VEX or
  EVEX one Intel's, in capitals (`vpaddq` is `VPADDQ`);
* an AVX-512 instruction writes its opmask before the destination
  (`VMOVDQU64.Z 0(DI), K1, Z0` is `vmovdqu64 zmm0 {k1}{z}, [rdi]`), with
  `.Z` for zeroing-masking and `.BCST` for a broadcast memory operand
  (`{1to8}`);
* an SSE shift's count is a signed byte (`PSRLO $-1, X3` is
  `psrldq xmm3, 255`), which the assembler encodes as the same byte.

Go's assembler may encode an instruction with other bytes than the model's
encoder (`Encode.lean`) does, and then does so as Intel's manual allows for
the same instruction: a shorter form (`mov eax, 31` for a `mov rax, 31`
whose value is below 2³², which zero-extends to the same value), the other
of two forms of one instruction (`vmovdqa`'s `6F` and `7F`), VEX where the
model's is EVEX between registers 0–15 (as `Print.lean`'s `EOp.ins` says
assemblers may), or a commutative instruction's sources in the order they
are written.

The printer is partial, and the emitter refuses code with an instruction it
refuses (`Printer.unencodable`): what the System V printer refuses, a read or
write of MXCSR (`ldmxcsr`, `stmxcsr`), which Go keeps
(`TCB/X86_64/Go/Target.lean`), a call through memory (`callm`), since `-spectre=ret` refuses `CALL mem`
(`cmd/internal/obj/x86/asm6.go`), and a frame whose size is in a register
(`allocDyn`, `freeDyn`), whose stack the assembler's stack-pointer table
and the linker's `NOSPLIT` check need as a constant.
-/

@[expose] public section

namespace VG.X86_64

/-- Go's name of a general-purpose register, at every size. -/
def Reg.go : Reg → String
  | .rax => "AX" | .rcx => "CX" | .rdx => "DX" | .rbx => "BX"
  | .rsp => "SP" | .rbp => "BP" | .rsi => "SI" | .rdi => "DI"
  | .r8 => "R8" | .r9 => "R9" | .r10 => "R10" | .r11 => "R11"
  | .r12 => "R12" | .r13 => "R13" | .r14 => "R14" | .r15 => "R15"

/-- Go's name of the low byte of a register (`Reg.name8`), or `none` for
`spl`, which Go's assembler does not take. -/
def Reg.go8 : Reg → Option String
  | .rax => "AL" | .rcx => "CL" | .rdx => "DL" | .rbx => "BL"
  | .rsp => none | .rbp => "BPB" | .rsi => "SIB" | .rdi => "DIB"
  | .r8 => "R8B" | .r9 => "R9B" | .r10 => "R10B" | .r11 => "R11B"
  | .r12 => "R12B" | .r13 => "R13B" | .r14 => "R14B" | .r15 => "R15B"

/-- `disp(base)(index*scale)`. -/
def MemOp.go (m : MemOp) : String :=
  (if m.disp = 0 then "" else toString m.disp) ++ s!"({m.base.go})" ++
    match m.index with
    | none => ""
    | some i => s!"({i.go}*{m.scale})"

/-- An operand in Go's syntax, or `none` for one Go's assembler does not take. -/
def Opnd.go : Opnd → Option String
  | .gpr r 8 => r.go8
  | .gpr r _ => r.go
  | .cl => "CX"
  | .ah => "AH"
  | .bh => "BH"
  | .vec n 128 => s!"X{n}"
  | .vec n 256 => s!"Y{n}"
  | .vec n _ => s!"Z{n}"
  | .k n => s!"K{n}"
  | .imm v => s!"${v}"
  | .imm8 v => s!"${v.toInt}"
  | .mem m _ _ => m.go
  | .raw _ => none

/-- Go's mnemonics where they are not Intel's in capitals: the SSE
instructions Go named before Intel (`cmd/internal/obj/x86/anames.go`), and
the general-purpose ones whose name differs other than by its size suffix. -/
def goRenames : List (String × String) :=
  [("movdqa", "MOVO"), ("movdqu", "MOVOU"), ("paddd", "PADDL"),
    ("punpckldq", "PUNPCKLLQ"), ("punpckhdq", "PUNPCKHLQ"), ("pmuludq", "PMULULQ"),
    ("psubd", "PSUBL"), ("packssdw", "PACKSSLW"), ("punpcklwd", "PUNPCKLWL"),
    ("punpckhwd", "PUNPCKHWL"), ("pcmpeqd", "PCMPEQL"), ("pmaddwd", "PMADDWL"),
    ("pslld", "PSLLL"), ("psrld", "PSRLL"), ("pslldq", "PSLLO"), ("psrldq", "PSRLO"),
    ("psrad", "PSRAL"),
    -- `movabs`, `mov`'s encoding of a 64-bit immediate, which Go chooses itself.
    ("movabs", "MOV"),
    -- `shld dst, src, n`, which Go writes as a `SHLQ` of three operands.
    ("shld", "SHL")]

/-- The instructions Go's assembler does not have. -/
def goMissing : List String := ["vsha512rnds2", "vsha512msg1", "vsha512msg2"]

/-- Go's suffix of an operation's size. -/
def sizeSuffix : Option Nat → String
  | some 8 => "B" | some 16 => "W" | some 32 => "L" | some 64 => "Q" | _ => ""

/-- Go's mnemonic of an instruction (see the module docs). -/
def Ins.goName (i : Ins) : String :=
  match i.mnem, i.ops with
  | "movzx", [_, .mem _ b _] => s!"MOV{sizeSuffix b}LZX"
  | "movzx", [_, .gpr _ b] => s!"MOV{sizeSuffix b}{sizeSuffix i.size}ZX"
  | "movzx", [_, .ah] | "movzx", [_, .bh] => "MOVBLZX"
  | "movsx", [_, .mem _ b _] => s!"MOV{sizeSuffix b}{sizeSuffix i.size}SX"
  | "imul", [_, _, _] => s!"IMUL3{sizeSuffix i.size}"
  | "cmove", _ => s!"CMOV{sizeSuffix i.size}EQ"
  | "cmovne", _ => s!"CMOV{sizeSuffix i.size}NE"
  | "cmovb", _ => s!"CMOV{sizeSuffix i.size}CS"
  | "cmovae", _ => s!"CMOV{sizeSuffix i.size}CC"
  | "cmova", _ => s!"CMOV{sizeSuffix i.size}HI"
  | "cmovbe", _ => s!"CMOV{sizeSuffix i.size}LS"
  | "cmovs", _ => s!"CMOV{sizeSuffix i.size}MI"
  | "cmovns", _ => s!"CMOV{sizeSuffix i.size}PL"
  | "cmovl", _ => s!"CMOV{sizeSuffix i.size}LT"
  | "cmovge", _ => s!"CMOV{sizeSuffix i.size}GE"
  | "cmovle", _ => s!"CMOV{sizeSuffix i.size}LE"
  | "cmovg", _ => s!"CMOV{sizeSuffix i.size}GT"
  | "sete", _ => "SETEQ" | "setne", _ => "SETNE" | "setb", _ => "SETCS" | "setae", _ => "SETCC"
  | "seta", _ => "SETHI" | "setbe", _ => "SETLS" | "sets", _ => "SETMI" | "setns", _ => "SETPL"
  | "setl", _ => "SETLT" | "setge", _ => "SETGE" | "setle", _ => "SETLE" | "setg", _ => "SETGT"
  | m, _ => ((goRenames.lookup m).getD m.toUpper) ++ sizeSuffix i.size

/-- The instruction in Go's syntax (see the module docs), or `none` if Go's
assembler does not have it or does not take its operands. -/
def Ins.go (i : Ins) : Option String := do
  guard !(goMissing.contains i.mnem)
  let ops ← i.ops.mapM Opnd.go
  let bcst := i.ops.any fun | .mem _ _ (some _) => true | _ => false
  let zero := match i.mask with | some (_, true) => ".Z" | _ => ""
  let name := i.goName ++ zero ++ (if bcst then ".BCST" else "")
  let ops ← match i.mask, ops with
    -- Go's assembler does not take `K0` as an opmask.
    | some (0, _), _ => none
    | some (k, _), d :: s => some (s.reverse ++ [s!"K{k}", d])
    | some _, [] => none
    | none, ops => some (if i.mnem == "cmp" then ops else ops.reverse)
  return if ops.isEmpty then name else name ++ " " ++ ", ".intercalate ops

end VG.X86_64

namespace VG.X86_64Go

open VG.X86_64

/-- `0x` and the two hexadecimal digits of a byte. -/
def hexByte (b : Nat) : String :=
  let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  "0x" ++ String.ofList [d (b / 16 % 16), d (b % 16)]

/-- The bytes `bs` of an instruction whose text is `t`, as Go's assembler
copies them: `BYTE $0x48; BYTE $0x89; BYTE $0xd8 // mov rax, rbx`. -/
def bytesLine (t : String) (bs : List Nat) : String :=
  "; ".intercalate (bs.map fun b => s!"BYTE ${hexByte b}") ++ s!"\t// {t}"

/-- The Go instruction of a frame's `sub` or `add` of the stack pointer, as
`ADJSP`, which the assembler must see (see the module docs); `none` for every
other instruction. -/
def frameGo : Instr → Option String
  | .subRsp bytes => some s!"ADJSP ${bytes}"
  | .addRsp bytes => some s!"ADJSP $-{bytes}"
  | _ => none

/-- The lines of an instruction: a frame's as `ADJSP` (`frameGo`), and
otherwise each instruction of its text as Go's (`Ins.go`), or, if Go's
assembler does not have it, as its bytes (`bytesLine`); each a `Line.code`
with the bytes of the model's encoding (`Instr.encode`; a `subRsp`'s have
its probe's), which the emitter writes only in a `BYTE` line. An instruction with no encoding is its text,
which the emitter refuses (`unencodable`), but `leaSym`, which `symLines`
prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i.encode with
  | none => i.asm.map .text
  | some bs =>
    match frameGo i with
    | some g => [.code g bs.flatten]
    | none => if i.ins.length == bs.length then
        (i.ins.zip bs).map fun (g, b) => .code (g.go.getD (bytesLine g.intel b)) b
      else i.asm.map .text

/-- The Go label of the structured code's label `n` (`labelNum`), and of
references to it (`nf`, `nb`): `Ln`. -/
def goLabel (ref : String) : String :=
  "L" ++ ((ref.dropEndWhile fun c => c == 'f' || c == 'b' || c == ':').toString)

/-- Go's name of a conditional branch. -/
def Cond.go : Cond → String
  | .e => "JEQ" | .ne => "JNE" | .b => "JCS" | .ae => "JCC" | .a => "JHI" | .be => "JLS"
  | .s => "JMI" | .ns => "JPL"
  | .l => "JLT" | .ge => "JGE" | .le => "JLE" | .g => "JGT"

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
  -- The Go emitter does not align its functions (`TCB/Go.lean`).
  funcAlign := []
  unencodable i := X86_64.printer.unencodable i <|>
    match i with
    | .leaSym .. => none
    | .ldmxcsr _ | .stmxcsr _ => some "it reads or writes MXCSR, which Go keeps"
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
its printer, and that a `subRsp`, printed without its probe, accesses none of
the stack. The Rust `cfg` and ABI string are not used: the Go emitter
(`TCB/Go.lean`) writes Go. -/
def emitter : Emitter isa := { X86_64.emitter with
  printer := printer
  frameAccesses
    | .push _ => [0]
    | _ => [] }

end VG.X86_64Go
