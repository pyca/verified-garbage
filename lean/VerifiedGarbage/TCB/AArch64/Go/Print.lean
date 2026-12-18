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
(`VOp.goAsm`: `sqdmulh`, `umull`, an instruction by element, `movi`, …), or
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

/-- Go's suffix of an operand size: `ADDW` is `add` of `w` registers. -/
def Size.go : Size → String
  | .w => "W"
  | .x => ""

/-- Go's name of a condition. -/
def CondCode.go : CondCode → String
  | .eq => "EQ" | .ne => "NE" | .hs => "HS" | .lo => "LO" | .mi => "MI" | .pl => "PL"
  | .vs => "VS" | .vc => "VC" | .hi => "HI" | .ls => "LS" | .ge => "GE" | .lt => "LT"
  | .gt => "GT" | .le => "LE"

/-- `V<n>.<t>`: a vector register with Go's name of an arrangement (`B16`
for `16b`, `S4` for `4s`). -/
def VReg.goArr (r : VReg) (t : String) : String := s!"V{r.index}.{t}"

/-- `V<n>.B16` -/
def VReg.goB (r : VReg) : String := r.goArr "B16"

/-- `V<n>.<E>[i]`: an element of a vector register. -/
def VReg.goElem (r : VReg) (e : String) (i : Nat) : String := s!"V{r.index}.{e}[{i}]"

/-- `V<n>`: a vector register as a scalar (`s<n>`, `q<n>`, …), as Go names it
in `VADDV`, `VUADDLV`, `SHA1C`, …. -/
def VReg.goScalar (r : VReg) : String := s!"V{r.index}"

/-- `F<n>`: the register of a load or store of `q<n>`. -/
def VReg.goF (r : VReg) : String := s!"F{r.index}"

def VArr.go : VArr → String
  | .s4 => "S4" | .d2 => "D2" | .b16 => "B16" | .h8 => "H8"

/-- Go's name of the element of an arrangement (`VArr.elem`). -/
def VArr.goElem : VArr → String
  | .s4 => "S" | .d2 => "D" | .b16 => "B" | .h8 => "H"

/-- `op src_n, …, src_1, dst` of Arm's `op dst, src_1, …, src_n`: the
operands in the opposite order. -/
def goRev (op : String) (dst : String) (srcs : List String) : String :=
  op ++ " " ++ ", ".intercalate (srcs.reverse ++ [dst])

/-- The same, with an immediate, which Arm writes last and Go first. -/
def goRevImm (op : String) (n : Nat) (dst : String) (srcs : List String) : String :=
  op ++ " " ++ ", ".intercalate (s!"${n}" :: srcs.reverse ++ [dst])

/-- `off(Rn)`. -/
def goMem (n : Reg) (off : Nat) : String := s!"{off}({n.go})"

def VLogicOp.go : VLogicOp → Option String
  | .and => "VAND" | .orr => "VORR" | .eor => "VEOR" | .bic | .orn => none

def VShiftOp.go : VShiftOp → Option String
  | .shl => "VSHL" | .ushr => "VUSHR" | .sri => "VSRI" | .sli => "VSLI" | .sshr => none
  | .usra => "VUSRA"

def VSelOp.go : VSelOp → String
  | .bsl => "VBSL" | .bit => "VBIT" | .bif => "VBIF"

def VPermOp.go : VPermOp → String
  | .zip1 => "VZIP1" | .zip2 => "VZIP2" | .trn1 => "VTRN1" | .trn2 => "VTRN2"
  | .uzp1 => "VUZP1" | .uzp2 => "VUZP2"

/-- `[Vn.B16, …]`: the `len` registers from `n` (`tableList`). -/
def goTableList (n : VReg) (len : Nat) : String :=
  "[" ++ ", ".intercalate ((List.range len).map fun i => (Nat.repeat VReg.succ i n).goB) ++ "]"

/-- An Advanced SIMD instruction as Go's (see the module docs), or `none`
for one Go 1.26's assembler does not have, the oldest Go the module
supports (`go/go.mod`): `cmhi`, `cmhs`, `bic`, `orn`, `not`, `sshr`,
`umull`, `umlal`, `mul`, `mla` and `mls` of vectors (which Go 1.27 has),
`sqdmulh` and `sqrdmulh`, an instruction by element but `dup` and `mov`
(`mulHE`), `movi` (`movi0`, which Go 1.28 has), the SM3 and SM4
instructions, the scalar `dup` (`dupS`), and SVE's `xar` (`xarS`). -/
def VOp.goAsm : VOp → Option String
  | .mov d n => goRev "VMOV" d.goB [n.goB]
  -- Go's `VMOVI` has no `2d` form before Go 1.28.
  | .movi0 _ => none
  | .dup a d n => goRev "VDUP" (d.goArr a.go) [n.go]
  | .ins a d i n => goRev "VMOV" (d.goElem a.goElem i) [n.go]
  | .dupS .. => none
  | .dupE a d n i => goRev "VDUP" (d.goArr a.go) [n.goElem a.goElem i]
  | .insE a d i n j => goRev "VMOV" (d.goElem a.goElem i) [n.goElem a.goElem j]
  | .cmeq a d n m => goRev "VCMEQ" (d.goArr a.go) [n.goArr a.go, m.goArr a.go]
  | .cmp .. => none
  | .bsel op d n m => goRev op.go d.goB [n.goB, m.goB]
  | .logic op d n m => op.go.map fun o => goRev o d.goB [n.goB, m.goB]
  | .not .. => none
  | .add a d n m => goRev "VADD" (d.goArr a.go) [n.goArr a.go, m.goArr a.go]
  | .sub a d n m => goRev "VSUB" (d.goArr a.go) [n.goArr a.go, m.goArr a.go]
  | .addv a d n => goRev "VADDV" d.goScalar [n.goArr a.go]
  | .uaddlv a d n => goRev "VUADDLV" d.goScalar [n.goArr a.go]
  | .shift op a d n sh => op.go.map fun o => goRevImm o sh (d.goArr a.go) [n.goArr a.go]
  | .ext d n m imm => goRevImm "VEXT" imm d.goB [n.goB, m.goB]
  | .rev .rev32b d n => goRev "VREV32" d.goB [n.goB]
  | .rev .rev32h d n => goRev "VREV32" (d.goArr "H8") [n.goArr "H8"]
  | .rev .rev64b d n => goRev "VREV64" d.goB [n.goB]
  | .rev .rev64s d n => goRev "VREV64" (d.goArr "S4") [n.goArr "S4"]
  | .perm op a d n m => goRev op.go (d.goArr a.go) [n.goArr a.go, m.goArr a.go]
  | .tbl d n m => goRev "VTBL" d.goB [goTableList n 1, m.goB]
  | .tblN x len d n m => goRev (if x then "VTBX" else "VTBL") d.goB [goTableList n len, m.goB]
  | .umull .. | .umlal .. | .umullH .. | .umlalH .. | .mul .. | .mla .. | .mls .. => none
  | .sqdmulh .. => none
  | .umin d n m => goRev "VUMIN" (d.goArr "S4") [n.goArr "S4", m.goArr "S4"]
  | .mulH .. | .mulHE .. => none
  | .pmull false d n m => goRev "VPMULL" (d.goArr "Q1") [n.goArr "D1", m.goArr "D1"]
  | .pmull true d n m => goRev "VPMULL2" (d.goArr "Q1") [n.goArr "D2", m.goArr "D2"]
  | .pmull8 false d n m => goRev "VPMULL" (d.goArr "H8") [n.goArr "B8", m.goArr "B8"]
  | .pmull8 true d n m => goRev "VPMULL2" (d.goArr "H8") [n.goArr "B16", m.goArr "B16"]
  | .aese d n => goRev "AESE" d.goB [n.goB]
  | .aesd d n => goRev "AESD" d.goB [n.goB]
  | .aesmc d n => goRev "AESMC" d.goB [n.goB]
  | .aesimc d n => goRev "AESIMC" d.goB [n.goB]
  | .sha1 op d n m =>
    goRev (match op with | .c => "SHA1C" | .p => "SHA1P" | .m => "SHA1M") d.goScalar
      [n.goScalar, m.goArr "S4"]
  | .sha1h d n => goRev "SHA1H" d.goScalar [n.goScalar]
  | .sha1su0 d n m => goRev "SHA1SU0" (d.goArr "S4") [n.goArr "S4", m.goArr "S4"]
  | .sha1su1 d n => goRev "SHA1SU1" (d.goArr "S4") [n.goArr "S4"]
  | .sha256h d n m => goRev "SHA256H" d.goScalar [n.goScalar, m.goArr "S4"]
  | .sha256h2 d n m => goRev "SHA256H2" d.goScalar [n.goScalar, m.goArr "S4"]
  | .sha256su0 d n => goRev "SHA256SU0" (d.goArr "S4") [n.goArr "S4"]
  | .sha256su1 d n m => goRev "SHA256SU1" (d.goArr "S4") [n.goArr "S4", m.goArr "S4"]
  | .sha512h d n m => goRev "SHA512H" d.goScalar [n.goScalar, m.goArr "D2"]
  | .sha512h2 d n m => goRev "SHA512H2" d.goScalar [n.goScalar, m.goArr "D2"]
  | .sha512su0 d n => goRev "SHA512SU0" (d.goArr "D2") [n.goArr "D2"]
  | .sha512su1 d n m => goRev "SHA512SU1" (d.goArr "D2") [n.goArr "D2", m.goArr "D2"]
  | .sm4e .. | .sm4ekey .. | .sm3ss1 .. | .sm3tt .. | .sm3partw1 .. | .sm3partw2 .. => none
  | .eor3 d n m a => goRev "VEOR3" d.goB [n.goB, m.goB, a.goB]
  | .bcax d n m a => goRev "VBCAX" d.goB [n.goB, m.goB, a.goB]
  | .rax1 d n m => goRev "VRAX1" (d.goArr "D2") [n.goArr "D2", m.goArr "D2"]
  | .xar d n m imm => goRevImm "VXAR" imm (d.goArr "D2") [n.goArr "D2", m.goArr "D2"]
  | .xarS .. => none

/-- `MOVZ`, `MOVN` or `MOVK` of `imm` shifted left by `16 hw`, `$(imm<<sh)`,
or `none` if `imm` is 0, which Go's assembler refuses ("zero shifts cannot
be handled correctly", `cmd/internal/obj/arm64/asm7.go`). -/
def goMovWide (op : String) (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat) : Option String :=
  if imm.toNat = 0 then none else some s!"{op}{sz.go} $({imm.toNat}<<{16 * hw}), {d.go}"

/-- Each instruction of the text of `i` (`Instr.asm`) as Go's instruction,
in order (see the module docs), or `none` for one Go's assembler does not
have, which `goCode` prints as its word; and for those `goCode` prints
itself (`alloc`, `free`, `blr`, `align`) and those the printer refuses. -/
def Instr.goAsm : Instr → Option (List String)
  | .add sz d n m => [goRev s!"ADD{sz.go}" d.go [n.go, m.go]]
  | .sub sz d n m => [goRev s!"SUB{sz.go}" d.go [n.go, m.go]]
  | .adds sz d n m => [goRev s!"ADDS{sz.go}" d.go [n.go, m.go]]
  | .adcs sz d n m => [goRev s!"ADCS{sz.go}" d.go [n.go, m.go]]
  | .subs sz d n m => [goRev s!"SUBS{sz.go}" d.go [n.go, m.go]]
  | .sbcs sz d n m => [goRev s!"SBCS{sz.go}" d.go [n.go, m.go]]
  | .adc sz d n m => [goRev s!"ADC{sz.go}" d.go [n.go, m.go]]
  | .sbc sz d n m => [goRev s!"SBC{sz.go}" d.go [n.go, m.go]]
  -- `CSEL cond, Rn, Rm, Rd` is `csel d, n, m, cond`.
  | .csel sz d n m => [s!"CSEL{sz.go} HS, {n.go}, {m.go}, {d.go}"]
  | .cselc sz d n m c => [s!"CSEL{sz.go} {c.go}, {n.go}, {m.go}, {d.go}"]
  | .csneg sz d n m c => [s!"CSNEG{sz.go} {c.go}, {n.go}, {m.go}, {d.go}"]
  | .tst sz n m => [s!"TST{sz.go} {m.go}, {n.go}"]
  -- `CCMP cond, Rn, $imm, $nzcv` is `ccmp n, #imm, #nzcv, cond`.
  | .ccmp sz n imm nzcv c => [s!"CCMP{sz.go} {c.go}, {n.go}, ${imm}, ${nzcv}"]
  | .adrSym .. => none
  | .allocDyn .. | .freeDyn _ => none
  | .addImm sz d n imm => [goRevImm s!"ADD{sz.go}" imm d.go [n.go]]
  | .subImm sz d n imm => [goRevImm s!"SUB{sz.go}" imm d.go [n.go]]
  | .logic op sz d n m =>
    [goRev ((match op with | .and => "AND" | .orr => "ORR" | .eor => "EOR") ++ sz.go) d.go [n.go, m.go]]
  -- `Rm@>sh`: `Rm` rotated right by `sh`.
  | .logicRor op sz d n m sh =>
    [goRev ((match op with | .and => "AND" | .orr => "ORR" | .eor => "EOR") ++ sz.go) d.go
      [n.go, s!"{m.go}@>{sh}"]]
  | .bicRor sz d n m sh => [goRev s!"BIC{sz.go}" d.go [n.go, s!"{m.go}@>{sh}"]]
  | .andImm d n bitN immr imms =>
    [goRevImm "AND" (decodeBitMask bitN immr imms).toNat d.go [n.go]]
  | .ror sz d n sh => [goRevImm s!"ROR{sz.go}" sh d.go [n.go]]
  | .extr sz d n m lsb => [goRevImm s!"EXTR{sz.go}" lsb d.go [n.go, m.go]]
  | .lsr sz d n sh => [goRevImm s!"LSR{sz.go}" sh d.go [n.go]]
  | .lsl sz d n sh => [goRevImm s!"LSL{sz.go}" sh d.go [n.go]]
  -- `MADD Rm, Ra, Rn, Rd` is `madd d, n, m, a`, `d = a + n * m`.
  | .madd sz d n m a => [s!"MADD{sz.go} {m.go}, {a.go}, {n.go}, {d.go}"]
  | .mul sz d n m => [goRev s!"MUL{sz.go}" d.go [n.go, m.go]]
  | .umulh d n m => [goRev "UMULH" d.go [n.go, m.go]]
  | .umaddl d n m a => [s!"UMADDL {m.go}, {a.go}, {n.go}, {d.go}"]
  | .umull d n m => [goRev "UMULL" d.go [n.go, m.go]]
  | .clz sz d n => [goRev s!"CLZ{sz.go}" d.go [n.go]]
  | .rbit sz d n => [goRev s!"RBIT{sz.go}" d.go [n.go]]
  | .rev32 d n => [goRev "REVW" d.go [n.go]]
  | .rev d n => [goRev "REV" d.go [n.go]]
  | .movz sz d imm hw => (goMovWide "MOVZ" sz d imm hw).map ([·])
  | .movn sz d imm hw => (goMovWide "MOVN" sz d imm hw).map ([·])
  | .movk sz d imm hw => (goMovWide "MOVK" sz d imm hw).map ([·])
  -- `MOVWU` loads a word and zero-extends it, as `ldr w` does.
  | .ldr .x t n off | .ldrTbl .x t n off .. => [s!"MOVD {goMem n off}, {t.go}"]
  | .ldr .w t n off | .ldrTbl .w t n off .. => [s!"MOVWU {goMem n off}, {t.go}"]
  | .str .x t n off => [s!"MOVD {t.go}, {goMem n off}"]
  | .str .w t n off => [s!"MOVW {t.go}, {goMem n off}"]
  | .ldrb t n off => [s!"MOVBU {goMem n off}, {t.go}"]
  | .strb t n off => [s!"MOVB {t.go}, {goMem n off}"]
  -- Go's assembler refuses a pair whose two registers are one ("constrained
  -- unpredictable behavior").
  | .ldp t1 t2 n off => if t1 == t2 then none else [s!"LDP {goMem n off}, ({t1.go}, {t2.go})"]
  | .stp t1 t2 n off => [s!"STP ({t1.go}, {t2.go}), {goMem n off}"]
  -- `RSP` is the stack pointer.
  | .ldrSp t off => [s!"MOVD {off}(RSP), {t.go}"]
  | .strSp t off => [s!"MOVD {t.go}, {off}(RSP)"]
  | .addSp d imm => [s!"ADD ${imm}, RSP, {d.go}"]
  | .vop op => op.goAsm.map ([·])
  | .ldrq t n off | .ldrqTbl t n off .. => [s!"FMOVQ {goMem n off}, {t.goF}"]
  | .strq t n off => [s!"FMOVQ {t.goF}, {goMem n off}"]
  | .ldpq t1 t2 n off =>
    if t1 == t2 then none else [s!"FLDPQ {goMem n off}, ({t1.goF}, {t2.goF})"]
  | .stpq t1 t2 n off => [s!"FSTPQ ({t1.goF}, {t2.goF}), {goMem n off}"]
  -- `umov` is Go's `VMOV` (`cmd/internal/obj/arm64/doc.go`).
  | .umov .w d n i => [s!"VMOV {n.goElem "S" i}, {d.go}"]
  | .umov .x d n i => [s!"VMOV {n.goElem "D" i}, {d.go}"]
  | .barrier .dsbSy => ["DSB $15"]
  | .barrier .isb => ["ISB $15"]
  | .barrier .sb => none
  | .blr _ | .push _ | .pop _ | .pushPair .. | .popPair .. | .alloc _ | .free _
  | .mrsDit _ | .msrDitImm _ | .align _ => none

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
