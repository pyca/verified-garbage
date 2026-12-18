module

public import VerifiedGarbage.TCB.AArch64.Print
public import VerifiedGarbage.TCB.AArch64.Go.Target

/-!
# Go (Plan 9) assembly printer for the AArch64 model

**Trusted.** Prints the AArch64 model's code for Go's assembler on
`GOARCH=arm64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/arm64`), as Go's instructions,
which the assembler encodes: each straight-line instruction of the model as
Go's instruction of the same operation on the same operands
(`Instr.goAsm`), so that the code reads as Go's own assembly does. Go's
syntax, as "A Quick Guide to Go's Assembler" and `cmd/internal/obj/arm64`'s
`doc.go` give it:

* the operands are in the opposite order of Arm's, the destination last
  (`ADD R2, R1, R0` is `add x0, x1, x2`), an immediate (`$n`) first, but
  a condition, which is first (`CSEL HS, R5, R0, R16` is
  `csel x16, x5, x0, hs`), and `MADD Rm, Ra, Rn, Rd` (`madd d, n, m, a`);
* a 32-bit instruction has the suffix `W` (`ADDW`), a register one name
  (`R0` is `x0` and `w0`); a load or store is a `MOV` of its size
  (`MOVD`, `MOVWU`, `MOVBU`, `FMOVQ` for `q<n>`, `F<n>`), its address
  `off(Rn)`, `RSP` the stack pointer;
* a shifted register is `Rm@>sh` (rotated right), a wide immediate
  `$(imm<<sh)`;
* an Advanced SIMD instruction is `V` and Arm's mnemonic (`VADD`, `umov`
  being `VMOV`), its register `V<n>.<arrangement>` with the arrangement
  written count last (`V0.S4` is `v0.4s`), an element `V<n>.S[i]`, a list of
  registers `[V0.B16, V1.B16]`.

Go's assembler encodes each of them as the model's encoder
(`TCB/AArch64/Encode.lean`) does: every instruction is one word, and Go's
the one Arm's manual gives for its operands. An instruction the assembler of
Go 1.26, the oldest Go the module supports (`go/go.mod`), does not have
(`Form.goName` is `none`: `sqdmulh`, `umull`, an instruction by element, `movi`, …), or
whose operands it refuses (a `movz`, `movn` or
`movk` of 0, an `ldp` of one register twice), is its machine code,
`WORD $<word>`, which the assembler only copies, followed by a comment with
the instruction's text (`Instr.asm`). Among Go's instructions is what the
assembler and linker must see:

* the frames, `alloc n` and `free n`, as `SUB $b, RSP` for each step `b` of
  the frame (each then its probe, `MOVD (RSP), ZR`: "Probes" in
  `TCB/AArch64/Print.lean`) and `ADD $b, RSP` for each part of its release
  (`freeParts`), each one instruction, which the assembler records in the
  function's `pcsp` table (Go 1.27 and
  later; `cmd/internal/obj/arm64/obj7.go`, `preprocess`), so that the
  linker's `NOSPLIT` check adds up the stack of every chain of calls from a
  stub (`TCB/AArch64/Go/Emit.lean`, "Stack");
* the branches (`CBZ`, `CBNZ`, and their 32-bit forms `CBZW`, `CBNZW`, and
  `JMP`) to Go labels, local to their `TEXT` (`L20`, … for the structured
  code's `20:`, …, `TCB/Print.lean`), and the call (`BL name<>(SB)`) of a
  file-local function, which the assembler and linker lay out;
* the address of a table of constants (`adrSym`), `MOVD $name<>(SB), Rd`,
  of a file-local symbol, which the assembler writes as `ADRP` and `ADD`,
  as the model's `adrSym` is;
* the return, `RET`, and the alignment `align k`, `PCALIGN $2^k`, which
  Go's assembler fills with `NOOP`s, as the model's `align` is
  (`TCB/AArch64/Print.lean`).

The printer is partial, and the emitter refuses code with an instruction it
refuses (`Printer.unencodable`):

* **Any instruction that names `x28`** (`Instr.namesG`), which holds Go's
  `g` at every instruction (`TCB/AArch64/Go/Target.lean`). Each register
  operand of an instruction is in its text (`Instr.asm`) as `x<n>` or
  `w<n>`, so an instruction names `x28` exactly when its text has the word
  `x28` or `w28`. Go's assembler refuses the name `R28` too, which a
  branch on `x28` would print (`Reg.go`), and the emitter refuses any line
  that names it (`TCB/AArch64/Go/Emit.lean`).
* **Every other write of the stack pointer**: `push`, `pop`, `pushPair` and
  `popPair`, writeback forms whose base is `sp`. Go 1.27's assembler
  tracks none of them, and Go 1.28's only the pair forms (upstream
  `b4a73154`), so the linker would not count their stack.
* `mrs`/`msr` of PSTATE.DIT, which Go keeps (`TCB/AArch64/Go/Target.lean`).

`blr xn` is Go's `CALL (Rn)`, which assembles to the same word. The linker's
trampolines (`cmd/link/internal/arm64/asm.go`) only rewrite direct calls, but
may change `x16` on the way of one; the model's `call` leaves `x16` and `x17`
unknown, so no proof carries a value in `x16` across a `bl`.
-/

@[expose] public section

namespace VG.AArch64

/-- Go's name of a general-purpose register: `R<n>`, which Go's assembler
refuses for `x28` (it is `g`). -/
def Reg.go (r : Reg) : String := s!"R{r.index}"

/-- Whether the instruction names `x28` (`x28` or `w28` in its text, which
names every register operand: see the module docs). -/
def Instr.namesG (i : Instr) : Bool :=
  i.asm.any fun t =>
    ((t.map fun c => if c.isAlphanum then c else ' ').splitOn " ").any fun w =>
      w == "x28" || w == "w28"

/-- Why the Go printer has no form for an instruction other than its
operands, or `none`. -/
def Instr.goRefused : Instr → Option String
  | .push _ | .pop _ | .pushPair .. | .popPair .. =>
    some "it moves the stack pointer in a form Go's assembler does not track"
  | .mrsDit _ | .msrDitImm _ => some "it reads or writes PSTATE.DIT, which Go keeps"
  | .allocDyn .. | .freeDyn _ => some "its frame's size is in a register, which Go's assembler \
      cannot record in the function's stack-pointer table (pcsp), nor its linker add up in the \
      NOSPLIT check; take a frame of a fixed size"
  | _ => none

/-- The bytes of a 32-bit instruction word, in the order they are in memory
(little-endian). -/
def wordBytes (w : Nat) : List Nat := [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

/-! ## Go's instructions -/

/-- Go's name of a condition. -/
def CondCode.go : CondCode → String
  | .eq => "EQ" | .ne => "NE" | .hs => "HS" | .lo => "LO" | .mi => "MI" | .pl => "PL"
  | .vs => "VS" | .vc => "VC" | .hi => "HI" | .ls => "LS" | .ge => "GE" | .lt => "LT"
  | .gt => "GT" | .le => "LE"

/-- Go's text of an operand (the Arm text is `Opd.arm`): `R<n>` for a general
register (either size), `RSP`, a vector register's arrangement `V<n>.S4`, an
element `V<n>.S[1]`, a scalar `V<n>`, `F<n>` for a `q` register of a load or
store, a table `[V<n>.B16, …]`, `$n` for an immediate (and for a bitmask, in
decimal), `$(imm<<sh)` for a wide immediate, a condition `HS`, `off(R<n>)` and
`off(RSP)` for memory, `R<n>@>sh` for a rotated register, and `(t1, t2)` for a
pair. -/
def Opd.go : Opd → String
  | .gpr _ r => r.go
  | .sp => "RSP"
  | .vec r n l => s!"V{r.index}.{l.toUpper}{n}"
  | .elem r l i => s!"V{r.index}.{l.toUpper}[{i}]"
  | .sca _ r => s!"V{r.index}"
  | .freg r => s!"F{r.index}"
  | .list r len =>
    "[" ++ ", ".intercalate ((List.range len).map fun i => s!"V{(Nat.repeat VReg.succ i r).index}.B16") ++ "]"
  | .imm n => s!"${n}"
  | .bitmask n => s!"${n}"
  | .wide v sh => s!"$({v}<<{sh})"
  | .cond c => c.go
  | .mem n off => s!"{off}({n.go})"
  | .spMem off => s!"{off}(RSP)"
  | .ror _ r sh => s!"{r.go}@>{sh}"
  | .pair a b => s!"({a.go}, {b.go})"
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

/-- The Go instructions of an instruction's lines, in order (`Form.go` of
`Instr.forms`), or `none` for one Go's assembler does not have. -/
def Instr.goAsm (i : Instr) : Option (List String) := i.forms.mapM Form.go

/-- The lines of an instruction: `SUB`/`ADD` of the stack pointer for a
frame (`alloc`, its probe `MOVD (RSP), ZR`, and `free`), `CALL (Rn)` for an
indirect call (`blr`, see the module docs), `PCALIGN` for `align`, and
otherwise each instruction of its text as Go's (`Instr.goAsm`); each a
`Line.code` with the bytes of the model's encoding (`Instr.encode`), which
the emitter does not write. An instruction Go's assembler does not have is
each word of its encoding as `WORD`, with its text as a comment. An
instruction with no encoding is its text, which the emitter refuses
(`unencodable`), but `adrSym`, which `symLines` prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i, i.encode with
  | .align k, _ => [.text s!"PCALIGN ${2 ^ k}"]
  | .alloc n, some _ => (frameSteps probeStep n).flatMap fun b =>
    match spImm 0x51000000 b with
    | some w => [.code s!"SUB ${b}, RSP" (wordBytes w),
        .code "MOVD (RSP), ZR" (wordBytes probeWord)]
    | none => [.text s!"SUB ${b}, RSP"]
  | .free n, some _ => (freeParts n).map fun b =>
    match spImm 0x11000000 b with
    | some w => .code s!"ADD ${b}, RSP" (wordBytes w)
    | none => .text s!"ADD ${b}, RSP"
  | .blr n, some [w] => [.code s!"CALL ({n.go})" (wordBytes w)]
  | _, some ws =>
    match i.goAsm with
    | some gs =>
      if gs.length == ws.length then (gs.zip ws).map fun (g, w) => .code g (wordBytes w)
      else i.asm.map .text
    | none =>
      if ws.length == i.asm.length then
        (ws.zip i.asm).map fun (w, t) => .code s!"WORD ${hex32 w}\t// {t}" (wordBytes w)
      else i.asm.map .text
  | _, none => i.asm.map .text

end VG.AArch64

namespace VG.AArch64Go

open VG.AArch64

/-- The Go label of the structured code's label `n` (`labelNum`), and of
references to it (`nf`, `nb`): `Ln`. -/
def goLabel (ref : String) : String :=
  "L" ++ ((ref.dropEndWhile fun c => c == 'f' || c == 'b' || c == ':').toString)

def printer : Printer isa where
  instr := Instr.goCode
  branch c l := match c with
    | .zero .x r => [.text s!"CBZ {r.go}, {goLabel l}"]
    | .zero .w r => [.text s!"CBZW {r.go}, {goLabel l}"]
    | .nonzero .x r => [.text s!"CBNZ {r.go}, {goLabel l}"]
    | .nonzero .w r => [.text s!"CBNZW {r.go}, {goLabel l}"]
  jump l := s!"JMP {goLabel l}"
  ret := [.code "RET" (wordBytes retWord)]
  call := "BL"
  -- The address of a file-local symbol: `MOVD $<name><>(SB), <reg>`, which
  -- the emitter writes from the register's name and the symbol.
  symLines
    | .adrSym d name => some [.sym d.go .bare name]
    | _ => none
  tables := AArch64.printer.tables
  -- Go aligns the function with `PCALIGN` at its start, which the emitter writes.
  funcAlign := []
  unencodable i :=
    if i.namesG then some "it names x28, which holds Go's g at every instruction" else
    match i.goRefused with
    | some why => some why
    | none => match i with
      | .align k =>
        if k ∈ [4, 5, 6] then none else some s!"`.p2align {k}`: only 4, 5 and 6 are allowed"
      | .adrSym .. => none
      | i => match i.encode with
        | none => some "an operand does not fit its field"
        | some ws => if ws.length == i.asm.length then none
          else some "its text and its encoding have different numbers of instructions"

/-- What the emitter needs of the target (`Emitter`). The Rust `cfg` and ABI
string are not used: the Go emitter (`TCB/Go.lean`) writes Go. -/
def emitter : Emitter isa where
  printer := printer
  rustCfg := AArch64.emitter.rustCfg
  rustAbi := "C"
  argAreaDoc ws := if ws.length - argRegs.length = 0 then none else
    some ("the arguments on the stack", false)
  reservedDoc n := if n = 0 then none else some s!"the {n} bytes of stack below the stack pointer"
  callBytes := 0
  frameBytes
    | .push _ => 16
    | .pushPair _ _ bytes | .alloc bytes => bytes
    | _ => 0
  frameAccesses := AArch64.emitter.frameAccesses

end VG.AArch64Go
