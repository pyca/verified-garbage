module

public import VerifiedGarbage.TCB.AArch64.Print
public import VerifiedGarbage.TCB.AArch64.Go.Target

/-!
# Go (Plan 9) assembly printer for the AArch64 model

**Trusted.** Prints the AArch64 model's code for Go's assembler on
`GOARCH=arm64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/arm64`). As the AAPCS64
printer (`TCB/AArch64/Print.lean`) prints `.inst <word>`, it prints each
straight-line instruction as its machine code (`TCB/AArch64/Encode.lean`),
`WORD $<word>`, which the assembler only copies, followed by a comment with
the instruction's text (`Instr.asm`). Only what the assembler must see is
printed as Go instructions:

* the frames, `alloc n` and `free n`, as `SUB $b, RSP` for each step `b` of
  the frame (each then its probe, as its word: "Probes" in
  `TCB/AArch64/Print.lean`) and `ADD $b, RSP` for each part of its release
  (`freeParts`), each one instruction, which the assembler records in the function's `pcsp` table (Go 1.27 and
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

/-- The lines of an instruction: `SUB`/`ADD` of the stack pointer for a
frame (`alloc`, `free`), `CALL (Rn)` for an indirect call (`blr`, see the
module docs), `PCALIGN` for `align`, and otherwise each word of
its encoding as `WORD`, with its text as a comment; each a `Line.code` with
the bytes of the model's encoding (`Instr.encode`). An instruction with no
encoding is its text, which the emitter refuses (`unencodable`), but
`adrSym`, which `symLines` prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i, i.encode with
  | .align k, _ => [.text s!"PCALIGN ${2 ^ k}"]
  | .alloc n, some _ => (frameSteps probeStep n).flatMap fun b =>
    match spImm 0x51000000 b with
    | some w => [.code s!"SUB ${b}, RSP" (wordBytes w),
        .code s!"WORD ${hex32 probeWord}\t// ldr xzr, [sp]" (wordBytes probeWord)]
    | none => [.text s!"SUB ${b}, RSP"]
  | .free n, some _ => (freeParts n).map fun b =>
    match spImm 0x11000000 b with
    | some w => .code s!"ADD ${b}, RSP" (wordBytes w)
    | none => .text s!"ADD ${b}, RSP"
  | .blr n, some [w] => [.code s!"CALL ({n.go})" (wordBytes w)]
  | _, some ws =>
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
