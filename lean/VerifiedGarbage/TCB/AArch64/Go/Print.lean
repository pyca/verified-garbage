module

public import VerifiedGarbage.TCB.AArch64.Print
public import VerifiedGarbage.TCB.AArch64.Go.Target

/-!
# Go (Plan 9) assembly printer for the AArch64 model

**Trusted.** Prints the AArch64 model's code for Go's assembler on
`GOARCH=arm64` (`go tool asm`; "A Quick Guide to Go's Assembler",
https://go.dev/doc/asm, and `cmd/internal/obj/arm64`), as Go's instructions,
which the assembler encodes: each straight-line instruction of the text the
AAPCS64 printer gives (`Instr.ins`, `TCB/AArch64/Print.lean`), the same
operation on the same operands, in Go's syntax (`Ins.go`), so that the code
reads as Go's own assembly does, and the two printers print the operands of
one table. Go's syntax, as "A Quick Guide to Go's Assembler" and
`cmd/internal/obj/arm64`'s `doc.go` give it:

* the operands are in the opposite order of Arm's, the destination last
  (`ADD R2, R1, R0` is `add x0, x1, x2`), an immediate (`$n`), Arm's last,
  first; but a condition, which is first, before the other operands in
  Arm's order and the destination (`CSEL HS, R5, R0, R16` is
  `csel x16, x5, x0, hs`), `MADD Rm, Ra, Rn, Rd` (`madd d, n, m, a`), and a
  store, whose address is last as in Arm's;
* a 32-bit instruction has the suffix `W` (`ADDW`), a register one name
  (`R0` is `x0` and `w0`); a load or store is a `MOV` of its size
  (`MOVD`, `MOVWU`, `MOVHU`, `MOVBU`, `FMOVQ` for `q<n>`, `F<n>`), as is `mov` of a
  register (`MOVD`), a pair `LDP`,
  `STP`, `FLDPQ` and `FSTPQ` of `(Rt1, Rt2)`, its address `off(Rn)`, or
  `(Rn)(Rm)` and `(Rn)(Rm<<sh)` with an offset in a register, or `off(Rn)` (or
  `(Rn)(Rm)`) with the suffix `.P` of a post-index one, `RSP`
  the stack pointer, `ZR` the zero register, and `ldr d<n>`, `str d<n>` and `fmov` are
  `FMOVD` of `F<n>` (`FMOVS` for `s<n>`);
* a shifted register is `Rm@>sh` (rotated right), `Rm<<sh` or `Rm>>sh`, a wide
  or shifted immediate `$(imm<<sh)`; `ubfx` and `bfxil` have the width between
  the source and the destination (`UBFX $lsb, Rn, $width, Rd`);
* an Advanced SIMD instruction is `V` and Arm's mnemonic (`VADD`, `umov`
  being `VMOV`), but the cryptographic ones (`AESE`, `SHA256H`), its
  register `V<n>.<arrangement>` with the arrangement written count last
  (`V0.S4` is `v0.4s`), an element `V<n>.S[i]`, a scalar `V<n>`, a list of
  registers `[V0.B16, V1.B16]`.

Go's assembler encodes each of them as the model's encoder
(`TCB/AArch64/Encode.lean`) does: every instruction is one word, and Go's
the one Arm's manual gives for its operands. An instruction the assembler of
Go 1.27, the oldest Go the module supports (`go/go.mod`: the oldest whose
assembler records `alloc`'s frames, below), does not have (`goMissing`:
`sqdmulh`, `sqrdmulh`, `movi`, …; and an instruction by element but `dup` and
`mov`, `mul v5.8h, v24.8h, v0.h[2]`, whose vector form Go has), or whose
operands it refuses (a `movz`, `movn` or `movk` of 0, an `ldp` of one
register twice) or encodes as another instruction (an `ldur` or `ldurh` whose
offset `ldr` or `ldrh` has too, and so the other sizes and the stores: one
`MOV` names both, and Go's assembler takes the scaled form; `#0, lsl #12`; a
byte's `[x<n>, x<m>, lsl #0]`),
is its machine code, `WORD $<word>`, which the assembler only copies,
followed by a comment with the instruction's text (`Instr.asm`). Among Go's
instructions is what the assembler and linker must see:

* the frames, `alloc n` and `free n`, as `SUB $b, RSP` for each step `b` of
  the frame and `ADD $b, RSP` for each part of its release
  (`freeParts`), without the probe the AAPCS64 printer writes after each step
  of `alloc` ("Probes" in `TCB/AArch64/Print.lean`), which a goroutine's stack
  has no use for ("The stack" in `TCB/Go.lean`) and which changes nothing the
  model has (it loads into the zero register); each is one instruction, which the assembler records in the function's `pcsp` table (Go 1.27 and
  later; `cmd/internal/obj/arm64/obj7.go`, `preprocess`), so that the
  linker's `NOSPLIT` check adds up the stack of every chain of calls from a
  stub (`TCB/AArch64/Go/Emit.lean`, "Stack");
* **Go's own frames**, the instructions `strLrPre`, `sturFp` and `subSp .x29 8`
  that open one and `ldurFp` and `ldrLrPost` that close it ("Go's frames" at
  `push` in `TCB/AArch64/Isa.lean`), which Go's assembler writes for a frame of
  `n - 16` bytes that a `TEXT` declares: the emitter declares it instead of
  writing them (`frame`, `TCB/AArch64/Go/Emit.lean`);
* **a frame inside a function**, `strLrPre n` and `ldrLrPost n` anywhere else, as
  `SUB $n, RSP` and `MOVD R30, 0(RSP)`, and `MOVD 0(RSP), R30` and
  `ADD $n, RSP`: the store and load with writeback in two instructions each,
  the only form in which the assembler records how the stack pointer moves.
  Together they leave the registers and memory `str x30, [sp, #-n]!` and
  `ldr x30, [sp], #n` do, and neither sets the flags; nothing else runs on a
  goroutine's stack between the two ("Go's frames" at `push`). The return
  address is where Go's unwinder reads it, at `0(RSP)`, and the highest word of
  the frame stays the caller's saved frame pointer;
* the branches (`CBZ`, `CBNZ`, and their 32-bit forms `CBZW`, `CBNZW`, `TBZ`, `TBNZ`, and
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

/-- Go's name of an arrangement, count last: `S4` for `4s`, `B16` for `16b`. -/
def goArr (a : String) : String :=
  (a.dropWhile Char.isDigit).toString.toUpper ++ (a.takeWhile Char.isDigit).toString

/-- An operand in Go's syntax, or `none` for one Go's assembler does not
take. -/
def Opnd.go : Opnd → Option String
  | .gpr r _ => r.go
  | .xzr => "ZR"
  | .sp => "RSP"
  | .imm n | .hex n => s!"${n}"
  -- Go's assembler refuses a zero immediate of `MOVZ`, `MOVN` and `MOVK`
  -- ("zero shifts cannot be handled correctly", `cmd/internal/obj/arm64/asm7.go`).
  | .wide v sh => if v = 0 then none else s!"$({v}<<{sh})"
  | .ror r _ sh => s!"{r.go}@>{sh}"
  | .shift r _ .lsl sh => s!"{r.go}<<{sh}"
  | .shift r _ .lsr sh => s!"{r.go}>>{sh}"
  | .cond c => c.name.toUpper
  | .vec r a => s!"V{r.index}.{goArr a}"
  | .elem r e i => s!"V{r.index}.{e.toUpper}[{i}]"
  | .scalar _ r => s!"V{r.index}"
  | .q r => s!"F{r.index}"
  | .list r len =>
    "[" ++ ", ".intercalate ((List.range len).map fun i => s!"V{(Nat.repeat VReg.succ i r).index}.B16") ++ "]"
  | .mem b off => s!"{(off.map toString).getD ""}({(b.map Reg.go).getD "RSP"})"
  | .memR b m none => s!"({b.go})({m.go})"
  -- An index that is not shifted has one encoding in Go's syntax, `lsl #0`'s not it.
  | .memR _ _ (some 0) => none
  | .memR b m (some k) => s!"({b.go})({m.go}<<{k})"
  | .memPost b off => s!"{off}({b.go})"
  | .memPostR b m => s!"({b.go})({m.go})"
  | .raw _ => none

/-- Whether an operand is an Advanced SIMD register. -/
def Opnd.simd : Opnd → Bool
  | .vec .. | .elem .. | .scalar .. | .list .. => true
  | _ => false

/-- The Advanced SIMD instructions Go 1.27's assembler does not have, the
oldest Go the module supports (`go/go.mod`): `sqdmulh` and `sqrdmulh`, `ssra`,
`movi` (which Go 1.28 has), and the SM3 and SM4 instructions. Of the others, it has
no form by element but `VDUP`'s and `VMOV`'s (`Ins.go`). -/
def goMissing : List String :=
  ["sqdmulh", "sqrdmulh", "ssra", "movi", "sm4e", "sm4ekey", "sm3ss1", "sm3tt1a",
    "sm3tt1b", "sm3tt2a", "sm3tt2b", "sm3partw1", "sm3partw2"]

/-- Whether an Advanced SIMD mnemonic is Go's without the prefix `V`. -/
def goCrypto (m : String) : Bool := m.startsWith "aes" || m.startsWith "sha"

/-- The instruction in Go's syntax (see the module docs), or `none` if Go's
assembler does not have it or does not take its operands. -/
def Ins.go (i : Ins) : Option String := do
  let w := match i.ops with | .gpr _ .w :: _ => "W" | _ => ""
  let p := if i.ops.any (· matches .memPost .. | .memPostR ..) then ".P" else ""
  let line := fun (name : String) (ops : List String) =>
    if ops.isEmpty then name else name ++ " " ++ ", ".intercalate ops
  match i.mnem, i.ops with
  | "dsb", [.raw "sy"] => return "DSB $15"
  | "isb", [] => return "ISB $15"
  | "sb", [] => none
  -- `umov` is Go's `VMOV` (`cmd/internal/obj/arm64/doc.go`).
  | "umov", _ => return line "VMOV" (← i.ops.mapM Opnd.go).reverse
  | "fmov", [.scalar "s" d, n] => return line "FMOVS" [← n.go, s!"F{d.index}"]
  | "fmov", [d, .scalar "s" n] => return line "FMOVS" [s!"F{n.index}", ← d.go]
  | "fmov", [.scalar _ d, n] => return line "FMOVD" [← n.go, s!"F{d.index}"]
  | "fmov", [d, .scalar _ n] => return line "FMOVD" [s!"F{n.index}", ← d.go]
  -- A scalar `dup`, which Go's `VDUP` does not have.
  | "dup", .scalar .. :: _ => none
  | m, ops =>
    let gs ← ops.mapM Opnd.go
    match m, ops, gs with
    -- `CSEL cond, Rn, Rm, Rd` is `csel d, n, m, cond`.
    | "csel", _, d :: s | "csinc", _, d :: s | "csneg", _, d :: s | "csinv", _, d :: s =>
      return line (m.toUpper ++ w) (s.getLast! :: s.dropLast ++ [d])
    -- `CCMP cond, Rn, $imm, $nzcv` is `ccmp n, #imm, #nzcv, cond`.
    | "ccmp", _, s => return line ("CCMP" ++ w) (s.getLast! :: s.dropLast)
    -- `MADD Rm, Ra, Rn, Rd` is `madd d, n, m, a`, `d = a + n * m`.
    | "madd", _, [d, n, m', a] | "umaddl", _, [d, n, m', a] =>
      return line (m.toUpper ++ w) [m', a, n, d]
    -- `MOVWU` loads a word and zero-extends it, as `ldr w` does.
    | "ldr", .gpr _ .w :: _, [t, a] => return line ("MOVWU" ++ p) [a, t]
    | "ldr", .q _ :: _, [t, a] => return line "FMOVQ" [a, t]
    | "ldr", .scalar "d" r :: _, [_, a] => return line ("FMOVD" ++ p) [a, s!"F{r.index}"]
    | "ldr", _, [t, a] => return line ("MOVD" ++ p) [a, t]
    | "str", .gpr _ .w :: _, [t, a] => return line ("MOVW" ++ p) [t, a]
    | "str", .q _ :: _, [t, a] => return line "FMOVQ" [t, a]
    | "str", .scalar "d" r :: _, [_, a] => return line "FMOVD" [s!"F{r.index}", a]
    | "str", _, [t, a] => return line ("MOVD" ++ p) [t, a]
    | "ldrb", _, [t, a] => return line ("MOVBU" ++ p) [a, t]
    | "strb", _, [t, a] => return line ("MOVB" ++ p) [t, a]
    | "ldrh", _, [t, a] => return line ("MOVHU" ++ p) [a, t]
    -- `MOVH` sign-extends the halfword it loads into the 64-bit register.
    | "ldrsh", _, [t, a] => return line "MOVH" [a, t]
    | "strh", _, [t, a] => return line ("MOVH" ++ p) [t, a]
    -- Go's `MOV`s are the unscaled `ldur` and `stur` only at an offset the
    -- `ldr` or `str` of the size does not have.
    | "ldurb", [_, .mem _ (some o)], [t, a] => if 0 ≤ o then none else return line "MOVBU" [a, t]
    | "sturb", [_, .mem _ (some o)], [t, a] => if 0 ≤ o then none else return line "MOVB" [t, a]
    | "sturh", [_, .mem _ (some o)], [t, a] =>
      if 0 ≤ o ∧ o % 2 = 0 then none else return line "MOVH" [t, a]
    | "ldur", [.gpr _ sz, .mem _ (some o)], [t, a] =>
      if 0 ≤ o ∧ o % sz.bytes = 0 then none
      else return line (if sz matches .w then "MOVWU" else "MOVD") [a, t]
    | "stur", [.gpr _ sz, .mem _ (some o)], [t, a] =>
      if 0 ≤ o ∧ o % sz.bytes = 0 then none
      else return line (if sz matches .w then "MOVW" else "MOVD") [t, a]
    | "stur", [.q _, .mem _ (some o)], [t, a] =>
      if 0 ≤ o ∧ o % 16 = 0 then none else return line "FMOVQ" [t, a]
    | "ldurh", [_, .mem _ (some o)], [t, a] =>
      if 0 ≤ o ∧ o % 2 = 0 then none else return line "MOVHU" [a, t]
    | "ldur", [.q _, .mem _ (some o)], [t, a] =>
      if 0 ≤ o ∧ o % 16 = 0 then none else return line "FMOVQ" [a, t]
    -- `mov` of a general-purpose register; of a vector's, `VMOV`, below.
    | "mov", [.gpr _ .x, .gpr _ .x], [d, n] | "mov", [.gpr _ .x, .xzr], [d, n] => return line "MOVD" [n, d]
    -- `MOVW` sign-extends into the 64-bit register, and `MOVWU` is `mov w`.
    | "mov", [.gpr _ .w, .gpr _ .w], [d, n] => return line "MOVWU" [n, d]
    | "ubfx", _, [d, n, l, k] | "bfxil", _, [d, n, l, k] => return line m.toUpper [l, n, k, d]
    -- Go's assembler refuses a pair whose two registers are one ("constrained
    -- unpredictable behavior").
    | "ldp", t :: _, [t1, t2, a] =>
      if t1 == t2 then none
      else return s!"{if t matches .q _ then "FLDPQ" else "LDP" ++ w}{p} {a}, ({t1}, {t2})"
    | "stp", t :: _, [t1, t2, a] =>
      return s!"{if t matches .q _ then "FSTPQ" else "STP" ++ w}{p} ({t1}, {t2}), {a}"
    | "ld1", _, [t, a] => return line ("VLD1" ++ p) [a, t]
    | "st1", _, [t, a] => return line ("VST1" ++ p) [t, a]
    | _, _, _ =>
      if ops.any Opnd.simd then
        -- Go's assembler has no instruction by element but `VDUP` and `VMOV`.
        if goMissing.contains m || (m != "dup" && m != "mov" && ops.any (· matches .elem ..)) then none
        else return line (if goCrypto m then m.toUpper else "V" ++ m.toUpper) gs.reverse
      else return line (m.toUpper ++ w) gs.reverse

/-- The lines of an instruction: `SUB`/`ADD` of the stack pointer for a
frame (`alloc`, each step without its probe, and `free`), and with the `MOVD` of
`R30` for `strLrPre` and `ldrLrPost`, `CALL (Rn)` for an
indirect call (`blr`, see the module docs), `PCALIGN` for `align`, and
otherwise each instruction of its text as Go's (`Ins.go`), or, if Go's
assembler does not have it, as the word of its encoding, `WORD`, with its
text as a comment; each a `Line.code` with the bytes of the model's
encoding (`Instr.encode`), which the emitter writes only in a `WORD` line.
An instruction with no encoding is its text, which the emitter refuses
(`unencodable`), but `adrSym`, which `symLines` prints. -/
def Instr.goCode (i : Instr) : List Line :=
  match i, i.encode with
  | .align k, _ => [.text s!"PCALIGN ${2 ^ k}"]
  | .alloc n, some _ => (frameSteps probeStep n).map fun b =>
    match spImm 0x51000000 b with
    | some w => .code s!"SUB ${b}, RSP" (wordBytes w)
    | none => .text s!"SUB ${b}, RSP"
  | .strLrPre n, some _ => [.text s!"SUB ${n}, RSP", .text "MOVD R30, 0(RSP)"]
  | .ldrLrPost n, some _ => [.text "MOVD 0(RSP), R30", .text s!"ADD ${n}, RSP"]
  | .sturFp, some [w] => [.code "MOVD R29, -8(RSP)" (wordBytes w)]
  | .ldurFp, some [w] => [.code "MOVD -8(RSP), R29" (wordBytes w)]
  | .free n, some _ => (freeParts n).map fun b =>
    match spImm 0x11000000 b with
    | some w => .code s!"ADD ${b}, RSP" (wordBytes w)
    | none => .text s!"ADD ${b}, RSP"
  | .blr n, some [w] => [.code s!"CALL ({n.go})" (wordBytes w)]
  | _, some ws =>
    if ws.length == i.ins.length then
      (i.ins.zip ws).map fun (g, w) =>
        .code (g.go.getD s!"WORD ${hex32 w}\t// {g.text}") (wordBytes w)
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
    | .bitClear r b => [.text s!"TBZ ${b}, {r.go}, {goLabel l}"]
    | .bitSet r b => [.text s!"TBNZ ${b}, {r.go}, {goLabel l}"]
    | .eq => [.text s!"BEQ {goLabel l}"]
    | .ne => [.text s!"BNE {goLabel l}"]
    | .hs => [.text s!"BHS {goLabel l}"]
    | .lo => [.text s!"BLO {goLabel l}"]
    | .mi => [.text s!"BMI {goLabel l}"]
    | .pl => [.text s!"BPL {goLabel l}"]
    | .hi => [.text s!"BHI {goLabel l}"]
    | .ls => [.text s!"BLS {goLabel l}"]
    | .ge => [.text s!"BGE {goLabel l}"]
    | .lt => [.text s!"BLT {goLabel l}"]
    | .gt => [.text s!"BGT {goLabel l}"]
    | .le => [.text s!"BLE {goLabel l}"]
  jump l := s!"JMP {goLabel l}"
  ret := [.code "RET" (wordBytes retWord)]
  call := "BL"
  -- The address of a file-local symbol: `MOVD $<name><>(SB), <reg>`, which
  -- the emitter writes from the register's name and the symbol.
  symLines
    | .adrSym d name => some [.sym d.go .bare name]
    | _ => none
  tables := AArch64.printer.tables
  -- The Go emitter does not align its functions (`TCB/Go.lean`).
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
    | .pushPair _ _ bytes | .alloc bytes | .strLrPre bytes => bytes
    | .sturFp => 8
    | _ => 0
  -- An `alloc`, printed without its probes, accesses none of the stack.
  frameAccesses
    | .push _ | .pushPair .. | .strLrPre _ | .sturFp => [0]
    | _ => []

end VG.AArch64Go
