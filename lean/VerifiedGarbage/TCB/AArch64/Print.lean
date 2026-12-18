module

public import VerifiedGarbage.TCB.AArch64.Encode
public import VerifiedGarbage.TCB.Print
public import VerifiedGarbage.TCB.AArch64.Target

/-!
# Printer for the AArch64 model

**Trusted.** Emits the GNU/LLVM assembler syntax used by Rust's
`asm!`/`naked_asm!` on AArch64.

Each straight-line instruction, and the return, is printed as its machine
code (`Encode.lean`), `.inst <word>`, after a line `// <the instruction's
text>`, which the emitter writes in the module's assembly file, not in its code
(`Rust.assembly`): the
assembler only copies the words. The branches (`cbz`, `cbnz`, `b`), the call
(`bl`), the address of a static (`adrp` and `add`, `symLines`) and
alignment (`.p2align`) are printed as text, for the assembler and linker to
lay out.

`align k` (`Isa.lean`) prints as `.p2align k`, which the assembler fills, in
a code section, with NOPs (`HINT #0`, `0xD503201F`: every A64 instruction is
four bytes, and every offset in a function a multiple of four, so NOPs
cover any padding). Unlike the padding after a function's `ret`
(`funcAlign`), this padding is executed when the code before it falls
through, so `align` is a NOP in the model: DDI 0487 C6.2, "NOP": "No
Operation does nothing, other than advance the value of the program counter
by 4. This instruction can be used for instruction alignment purposes." NOP
is in the base A64 instruction set, so `align` requires no feature. The
printer refuses any `k` but 4, 5 and 6 (16-, 32- and 64-byte boundaries):
padding to more than a function's own 64-byte alignment (`funcAlign`) would
not align anything relative to it.

## Probes

After it moves the stack pointer, `alloc` loads the lowest doubleword of the
stack it takes into `xzr` (`ldr xzr, [sp]`); a frame of more than a page is a
`sub` and a load for each of its steps (`frameSteps probeStep`), so that the
stack is accessed as it is taken, a page at most below what was before, and frames that nest, in one function or across calls, never
reach past the guard page below the stack before an access faults in it
(`Rust.checkProbes`). The model has no such load, which it would not see: it
changes no memory, and no register (DDI 0487, C6.2 "LDR (immediate)": `X[t,
64] = data`, and `Rt = 31` names `xzr`, whose writes are ignored). Its address
is `sp`'s, which is public, and in the frame, which is writable. Every other
push of a frame stores at the stack pointer it leaves.

`allocDyn r tmp max`, whose frame's size is in `r`, is a loop: it moves `sp`
down a page and probes there while it is more than a page above the frame's
bottom (`loopSteps`), then moves it to the bottom and stores the back chain
there, which accesses the stack at the stack pointer it leaves. Its
branches are text, with labels of their own (`4` and `5`, which
`Printer.lower`'s never are), as the structured code's are.
-/

@[expose] public section

namespace VG.AArch64

/-- A condition code's mnemonic suffix. -/
def CondCode.name : CondCode → String
  | .eq => "eq" | .ne => "ne" | .hs => "hs" | .lo => "lo" | .mi => "mi" | .pl => "pl"
  | .vs => "vs" | .vc => "vc" | .hi => "hi" | .ls => "ls" | .ge => "ge" | .lt => "lt"
  | .gt => "gt" | .le => "le"

/-- `w<n>` or `x<n>`. -/
def Reg.name (sz : Size) (r : Reg) : String :=
  match sz with
  | .w => s!"w{r.index}"
  | .x => s!"x{r.index}"

/-- `v<n>.<t>` -/
def VReg.arr (r : VReg) (t : String) : String := s!"v{r.index}.{t}"

def VLogicOp.name : VLogicOp → String
  | .and => "and" | .orr => "orr" | .eor => "eor" | .bic => "bic" | .orn => "orn"

def VShiftOp.name : VShiftOp → String
  | .shl => "shl" | .ushr => "ushr" | .sri => "sri" | .sli => "sli" | .sshr => "sshr"
  | .usra => "usra"

def VSelOp.name : VSelOp → String
  | .bsl => "bsl" | .bit => "bit" | .bif => "bif"

def VPermOp.name : VPermOp → String
  | .zip1 => "zip1" | .zip2 => "zip2" | .trn1 => "trn1" | .trn2 => "trn2" | .uzp1 => "uzp1"
  | .uzp2 => "uzp2"

def VMulHOp.name : VMulHOp → String
  | .mul => "mul" | .mla => "mla" | .mls => "mls" | .sqdmulh => "sqdmulh" | .sqrdmulh => "sqrdmulh"

def VCmpOp.name : VCmpOp → String
  | .hi => "cmhi" | .hs => "cmhs"

def Sha1Op.name : Sha1Op → String
  | .c => "sha1c" | .p => "sha1p" | .m => "sha1m"

/-- A `q` register, `q<n>`, of an Advanced SIMD load or store (`VReg.q`). -/
def VReg.q (r : VReg) : String := s!"q{r.index}"

/-- The number of lanes of an arrangement: `4` for `4s`. -/
def VArr.count : VArr → Nat
  | .s4 => 4 | .d2 => 2 | .b16 => 16 | .h8 => 8

/-- The lane letter of an arrangement: `s` for `4s`. -/
def VArr.lane : VArr → Char
  | .s4 => 's' | .d2 => 'd' | .b16 => 'b' | .h8 => 'h'

/-- The general register of `dup` and `mov` from a general register: `x` for
`2d`, `w` for the others. -/
def VArr.gp : VArr → Size
  | .d2 => .x | .s4 | .b16 | .h8 => .w

/-- The lane letter of the scalar that `addv` (`long` false) or `uaddlv` (`long`
true) writes: `b`, `h`, `s` or `d`, and `q` for `uaddlv` of `2d`. -/
def scalarLane : VArr → Bool → Char
  | .s4, false => 's' | .s4, true => 'd' | .d2, false => 'd' | .d2, true => 'q'
  | .b16, false => 'b' | .b16, true => 'h' | .h8, false => 'h' | .h8, true => 's'

def LogicOp.name : LogicOp → String
  | .and => "and" | .orr => "orr" | .eor => "eor"

/-! ## Each instruction once, in both syntaxes

An instruction's text is a list of `Form`s, one for each of its lines. A form
has its mnemonic and operands in Arm's order, which `Form.arm` writes, and says
how Go's assembler writes the same instruction (`Form.go` in
`TCB/AArch64/Go/Print.lean`): Go's mnemonic and its operands' order. So each
instruction is listed once, with both syntaxes' texts computed from it. -/

/-- An operand of an instruction. Arm's syntax and Go's assembler write each
kind of operand differently: `Opd.arm` here, `Opd.go` in `Go/Print.lean`. -/
inductive Opd where
  /-- `w<n>` or `x<n>`, by the size; Go's `R<n>`. -/
  | gpr (sz : Size) (r : Reg)
  /-- `sp`; Go's `RSP`. -/
  | sp
  /-- `v<n>.<count><lane>`, a vector register's arrangement (`v0.4s`); Go's
  `V<n>.S4`. -/
  | vec (r : VReg) (count : Nat) (lane : Char)
  /-- `v<n>.<lane>[i]`, an element of a vector register (`v0.s[1]`); Go's
  `V<n>.S[1]`. -/
  | elem (r : VReg) (lane : Char) (i : Nat)
  /-- `<lane><n>`, a scalar of a vector register (`s0`, `q1`); Go's `V<n>`. -/
  | sca (lane : Char) (r : VReg)
  /-- `q<n>`, the register of an Advanced SIMD load or store; Go's `F<n>`. -/
  | freg (r : VReg)
  /-- `{v<n>.16b, …}`, `len` consecutive registers from `r` (`tbl`'s table);
  Go's `[V<n>.B16, …]`. -/
  | list (r : VReg) (len : Nat)
  /-- `#n`; Go's `$n`. -/
  | imm (n : Nat)
  /-- `#0x<hex>`, the bitmask `n` of a logical immediate; Go writes it in
  decimal, `$n`. -/
  | bitmask (n : Nat)
  /-- `#imm, lsl #sh`, a `movz`-style wide immediate; Go's `$(imm<<sh)`. -/
  | wide (imm sh : Nat)
  /-- `hs`, a condition; Go's `HS`. -/
  | cond (c : CondCode)
  /-- `[x<n>, #off]`; Go's `off(R<n>)`. -/
  | mem (n : Reg) (off : Nat)
  /-- `[sp, #off]`; Go's `off(RSP)`. -/
  | spMem (off : Nat)
  /-- `x<n>, ror #sh`, a register rotated right, as two of Arm's operands;
  Go's `R<n>@>sh`. -/
  | ror (sz : Size) (r : Reg) (sh : Nat)
  /-- `t1, t2`, two registers of a pair, as two of Arm's operands; Go's
  `(t1, t2)`, one operand. -/
  | pair (a b : Opd)
  /-- Text of one syntax only: `arm` in Arm's, `go` in Go's. An empty `arm` is
  no operand (`isb`). -/
  | raw (arm go : String)

/-- An instruction's text (one of its lines): its mnemonic and its operands, in
Arm's order, and how Go's assembler writes it. `goName` is Go's mnemonic, `none`
for an instruction Go's assembler does not have; `goOrd` is the order of Go's
operands, as indices into `ops`, `none` for the reverse of Arm's order (what
most three-operand instructions are: `add d, n, m` is Go's `ADD m, n, d`). -/
structure Form where
  mnem : String
  ops : List Opd
  goName : Option String := none
  goOrd : Option (List Nat) := none

/-- The Arm text of an operand. -/
def Opd.arm : Opd → String
  | .gpr sz r => r.name sz
  | .sp => "sp"
  | .vec r n l => s!"v{r.index}.{n}{l}"
  | .elem r l i => s!"v{r.index}.{l}[{i}]"
  | .sca l r => s!"{l}{r.index}"
  | .freg r => r.q
  | .list r len =>
    "{" ++ ", ".intercalate ((List.range len).map fun i => (Nat.repeat VReg.succ i r).arr "16b") ++ "}"
  | .imm n => s!"#{n}"
  | .bitmask n => s!"#0x{String.ofList (Nat.toDigits 16 n)}"
  | .wide v sh => s!"#{v}, lsl #{sh}"
  | .cond c => c.name
  | .mem n off => s!"[{n.name .x}, #{off}]"
  | .spMem off => s!"[sp, #{off}]"
  | .ror sz r sh => s!"{r.name sz}, ror #{sh}"
  | .pair a b => s!"{a.arm}, {b.arm}"
  | .raw arm _ => arm

/-- The Arm text of a form, as the assembler reads it. -/
def Form.arm (f : Form) : String :=
  match (f.ops.map Opd.arm).filter (· ≠ "") with
  | [] => f.mnem
  | os => f.mnem ++ " " ++ ", ".intercalate os

/-- Go's suffix of an operand size: `ADDW` is the 32-bit `add`. -/
def goSfx : Size → String
  | .w => "W" | .x => ""

/-- A vector instruction, whose Go name is its mnemonic in capitals with `V`. -/
def vf (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops, goName := some ("V" ++ m.toUpper) }

/-- A general-register instruction, whose Go name is its mnemonic in capitals,
with the size's suffix. -/
def gf (sz : Size) (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops, goName := some (m.toUpper ++ goSfx sz) }

/-- An instruction whose Go name is its mnemonic in capitals. -/
def uf (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops, goName := some m.toUpper }

/-- An instruction Go's assembler does not have. -/
def xf (m : String) (ops : List Opd) : Form :=
  { mnem := m, ops := ops }

/-- A store, whose Go operands are in Arm's order (`str t, [n, #off]` is Go's
`MOVD t, off(n)`). -/
def stF (m : String) (ops : List Opd) (go : String) : Form :=
  { mnem := m, ops := ops, goName := some go, goOrd := some (List.range ops.length) }

def vlogicGo : VLogicOp → Option String
  | .and => some "VAND" | .orr => some "VORR" | .eor => some "VEOR" | .bic | .orn => none

def vshiftGo : VShiftOp → Option String
  | .shl => some "VSHL" | .ushr => some "VUSHR" | .sri => some "VSRI" | .sli => some "VSLI"
  | .sshr => none | .usra => some "VUSRA"

def sm3ttName : Sm3TtOp → String
  | .tt1a => "sm3tt1a" | .tt1b => "sm3tt1b" | .tt2a => "sm3tt2a" | .tt2b => "sm3tt2b"

/-- Each Advanced SIMD instruction, as its form. -/
def VOp.form : VOp → Form
  | .mov d n => vf "mov" [.vec d 16 'b', .vec n 16 'b']
  | .movi0 d => xf "movi" [.vec d 2 'd', .imm 0]
  | .dup a d n => vf "dup" [.vec d a.count a.lane, .gpr a.gp n]
  | .ins a d i n => vf "mov" [.elem d a.lane i, .gpr a.gp n]
  | .dupS d n i => xf "dup" [.sca 's' d, .elem n 's' i]
  | .dupE a d n i => vf "dup" [.vec d a.count a.lane, .elem n a.lane i]
  | .insE a d i n j => vf "mov" [.elem d a.lane i, .elem n a.lane j]
  | .cmeq a d n m =>
    vf "cmeq" [.vec d a.count a.lane, .vec n a.count a.lane, .vec m a.count a.lane]
  | .cmp op a d n m =>
    xf (VCmpOp.name op) [.vec d a.count a.lane, .vec n a.count a.lane, .vec m a.count a.lane]
  | .bsel op d n m => vf op.name [.vec d 16 'b', .vec n 16 'b', .vec m 16 'b']
  | .logic op d n m =>
    { mnem := VLogicOp.name op, ops := [.vec d 16 'b', .vec n 16 'b', .vec m 16 'b'],
      goName := vlogicGo op }
  | .not d n => xf "not" [.vec d 16 'b', .vec n 16 'b']
  | .add a d n m =>
    vf "add" [.vec d a.count a.lane, .vec n a.count a.lane, .vec m a.count a.lane]
  | .sub a d n m =>
    vf "sub" [.vec d a.count a.lane, .vec n a.count a.lane, .vec m a.count a.lane]
  | .addv a d n => vf "addv" [.sca (scalarLane a false) d, .vec n a.count a.lane]
  | .uaddlv a d n => vf "uaddlv" [.sca (scalarLane a true) d, .vec n a.count a.lane]
  | .shift op a d n sh =>
    { mnem := VShiftOp.name op, ops := [.vec d a.count a.lane, .vec n a.count a.lane, .imm sh],
      goName := vshiftGo op }
  | .ext d n m imm => vf "ext" [.vec d 16 'b', .vec n 16 'b', .vec m 16 'b', .imm imm]
  | .rev .rev32b d n => vf "rev32" [.vec d 16 'b', .vec n 16 'b']
  | .rev .rev32h d n => vf "rev32" [.vec d 8 'h', .vec n 8 'h']
  | .rev .rev64b d n => vf "rev64" [.vec d 16 'b', .vec n 16 'b']
  | .rev .rev64s d n => vf "rev64" [.vec d 4 's', .vec n 4 's']
  | .perm op a d n m =>
    vf (VPermOp.name op) [.vec d a.count a.lane, .vec n a.count a.lane, .vec m a.count a.lane]
  | .tbl d n m => vf "tbl" [.vec d 16 'b', .list n 1, .vec m 16 'b']
  | .tblN x len d n m =>
    { mnem := if x then "tbx" else "tbl", ops := [.vec d 16 'b', .list n len, .vec m 16 'b'],
      goName := some (if x then "VTBX" else "VTBL") }
  | .umull false d n m => xf "umull" [.vec d 2 'd', .vec n 2 's', .vec m 2 's']
  | .umull true d n m => xf "umull2" [.vec d 2 'd', .vec n 4 's', .vec m 4 's']
  | .umlal false d n m => xf "umlal" [.vec d 2 'd', .vec n 2 's', .vec m 2 's']
  | .umlal true d n m => xf "umlal2" [.vec d 2 'd', .vec n 4 's', .vec m 4 's']
  | .umullH false d n m => xf "umull" [.vec d 4 's', .vec n 4 'h', .vec m 4 'h']
  | .umullH true d n m => xf "umull2" [.vec d 4 's', .vec n 8 'h', .vec m 8 'h']
  | .umlalH false d n m => xf "umlal" [.vec d 4 's', .vec n 4 'h', .vec m 4 'h']
  | .umlalH true d n m => xf "umlal2" [.vec d 4 's', .vec n 8 'h', .vec m 8 'h']
  | .mul d n m => xf "mul" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .mla d n m => xf "mla" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .mls d n m => xf "mls" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .sqdmulh d n m => xf "sqdmulh" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .umin d n m => vf "umin" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .mulH op d n m => xf (VMulHOp.name op) [.vec d 8 'h', .vec n 8 'h', .vec m 8 'h']
  | .mulHE op d n m i => xf (VMulHOp.name op) [.vec d 8 'h', .vec n 8 'h', .elem m 'h' i]
  | .pmull false d n m => vf "pmull" [.vec d 1 'q', .vec n 1 'd', .vec m 1 'd']
  | .pmull true d n m => vf "pmull2" [.vec d 1 'q', .vec n 2 'd', .vec m 2 'd']
  | .pmull8 false d n m => vf "pmull" [.vec d 8 'h', .vec n 8 'b', .vec m 8 'b']
  | .pmull8 true d n m => vf "pmull2" [.vec d 8 'h', .vec n 16 'b', .vec m 16 'b']
  | .aese d n => uf "aese" [.vec d 16 'b', .vec n 16 'b']
  | .aesd d n => uf "aesd" [.vec d 16 'b', .vec n 16 'b']
  | .aesmc d n => uf "aesmc" [.vec d 16 'b', .vec n 16 'b']
  | .aesimc d n => uf "aesimc" [.vec d 16 'b', .vec n 16 'b']
  | .sha1 op d n m => uf (Sha1Op.name op) [.sca 'q' d, .sca 's' n, .vec m 4 's']
  | .sha1h d n => uf "sha1h" [.sca 's' d, .sca 's' n]
  | .sha1su0 d n m => uf "sha1su0" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .sha1su1 d n => uf "sha1su1" [.vec d 4 's', .vec n 4 's']
  | .sha256h d n m => uf "sha256h" [.sca 'q' d, .sca 'q' n, .vec m 4 's']
  | .sha256h2 d n m => uf "sha256h2" [.sca 'q' d, .sca 'q' n, .vec m 4 's']
  | .sha256su0 d n => uf "sha256su0" [.vec d 4 's', .vec n 4 's']
  | .sha256su1 d n m => uf "sha256su1" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .sha512h d n m => uf "sha512h" [.sca 'q' d, .sca 'q' n, .vec m 2 'd']
  | .sha512h2 d n m => uf "sha512h2" [.sca 'q' d, .sca 'q' n, .vec m 2 'd']
  | .sha512su0 d n => uf "sha512su0" [.vec d 2 'd', .vec n 2 'd']
  | .sha512su1 d n m => uf "sha512su1" [.vec d 2 'd', .vec n 2 'd', .vec m 2 'd']
  | .sm4e d n => xf "sm4e" [.vec d 4 's', .vec n 4 's']
  | .sm4ekey d n m => xf "sm4ekey" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .sm3ss1 d n m a => xf "sm3ss1" [.vec d 4 's', .vec n 4 's', .vec m 4 's', .vec a 4 's']
  | .sm3tt op d n m i => xf (sm3ttName op) [.vec d 4 's', .vec n 4 's', .elem m 's' i]
  | .sm3partw1 d n m => xf "sm3partw1" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .sm3partw2 d n m => xf "sm3partw2" [.vec d 4 's', .vec n 4 's', .vec m 4 's']
  | .eor3 d n m a => vf "eor3" [.vec d 16 'b', .vec n 16 'b', .vec m 16 'b', .vec a 16 'b']
  | .bcax d n m a => vf "bcax" [.vec d 16 'b', .vec n 16 'b', .vec m 16 'b', .vec a 16 'b']
  | .rax1 d n m => vf "rax1" [.vec d 2 'd', .vec n 2 'd', .vec m 2 'd']
  | .xar d n m imm => vf "xar" [.vec d 2 'd', .vec n 2 'd', .vec m 2 'd', .imm imm]
  | .xarS d m rot =>
    xf "xar" [.raw s!"z{d.index}.s" "", .raw s!"z{d.index}.s" "", .raw s!"z{m.index}.s" "", .imm rot]

/-- The Go name of a general-register instruction's `W`-sized form and its
`MOVZ`/`MOVN`/`MOVK`; a zero wide immediate is refused by Go's assembler. -/
def wideForm (op : String) (sz : Size) (d : Reg) (imm : BitVec 16) (hw : Nat) : Form :=
  { mnem := op.toLower, ops := [.gpr sz d, .wide imm.toNat (16 * hw)], goOrd := none,
    goName := if imm.toNat = 0 then none else some (op ++ goSfx sz) }

/-- The forms of an instruction's lines, in order: each line of its text (`asm`). -/
def Instr.forms : Instr → List Form
  | .add sz d n m => [gf sz "add" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .sub sz d n m => [gf sz "sub" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .adds sz d n m => [gf sz "adds" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .adcs sz d n m => [gf sz "adcs" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .subs sz d n m => [gf sz "subs" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .sbcs sz d n m => [gf sz "sbcs" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .adc sz d n m => [gf sz "adc" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .sbc sz d n m => [gf sz "sbc" [.gpr sz d, .gpr sz n, .gpr sz m]]
  -- Go's `CSEL` takes the condition first, then the sources in Arm's order.
  | .csel sz d n m =>
    [{ mnem := "csel", ops := [.gpr sz d, .gpr sz n, .gpr sz m, .cond .hs],
       goName := some ("CSEL" ++ goSfx sz), goOrd := some [3, 1, 2, 0] }]
  | .tst sz n m => [gf sz "tst" [.gpr sz n, .gpr sz m]]
  -- Go's `CCMP` takes the condition first: `CCMP cond, Rn, $imm, $nzcv`.
  | .ccmp sz n imm nzcv c =>
    [{ mnem := "ccmp", ops := [.gpr sz n, .imm imm, .imm nzcv, .cond c],
       goName := some ("CCMP" ++ goSfx sz), goOrd := some [3, 0, 1, 2] }]
  | .cselc sz d n m c =>
    [{ mnem := "csel", ops := [.gpr sz d, .gpr sz n, .gpr sz m, .cond c],
       goName := some ("CSEL" ++ goSfx sz), goOrd := some [3, 1, 2, 0] }]
  | .csneg sz d n m c =>
    [{ mnem := "csneg", ops := [.gpr sz d, .gpr sz n, .gpr sz m, .cond c],
       goName := some ("CSNEG" ++ goSfx sz), goOrd := some [3, 1, 2, 0] }]
  | .adrSym d name =>
    [xf "adrp" [.gpr .x d, .raw name ""], xf "add" [.gpr .x d, .gpr .x d, .raw s!":lo12:{name}" ""]]
  | .addImm sz d n imm => [gf sz "add" [.gpr sz d, .gpr sz n, .imm imm]]
  | .subImm sz d n imm => [gf sz "sub" [.gpr sz d, .gpr sz n, .imm imm]]
  | .logic op sz d n m => [gf sz (LogicOp.name op) [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .logicRor op sz d n m sh =>
    [gf sz (LogicOp.name op) [.gpr sz d, .gpr sz n, .ror sz m sh]]
  | .bicRor sz d n m sh => [gf sz "bic" [.gpr sz d, .gpr sz n, .ror sz m sh]]
  | .andImm d n bitN immr imms =>
    [gf .x "and" [.gpr .x d, .gpr .x n, .bitmask (decodeBitMask bitN immr imms).toNat]]
  | .ror sz d n sh => [gf sz "ror" [.gpr sz d, .gpr sz n, .imm sh]]
  | .extr sz d n m lsb => [gf sz "extr" [.gpr sz d, .gpr sz n, .gpr sz m, .imm lsb]]
  | .lsr sz d n sh => [gf sz "lsr" [.gpr sz d, .gpr sz n, .imm sh]]
  | .lsl sz d n sh => [gf sz "lsl" [.gpr sz d, .gpr sz n, .imm sh]]
  -- Go's `MADD Rm, Ra, Rn, Rd`.
  | .madd sz d n m a =>
    [{ mnem := "madd", ops := [.gpr sz d, .gpr sz n, .gpr sz m, .gpr sz a],
       goName := some ("MADD" ++ goSfx sz), goOrd := some [2, 3, 1, 0] }]
  | .mul sz d n m => [gf sz "mul" [.gpr sz d, .gpr sz n, .gpr sz m]]
  | .umulh d n m => [gf .x "umulh" [.gpr .x d, .gpr .x n, .gpr .x m]]
  | .blr n => [xf "blr" [.gpr .x n]]
  -- Go's `UMADDL Rm, Ra, Rn, Rd`.
  | .umaddl d n m a =>
    [{ mnem := "umaddl", ops := [.gpr .x d, .gpr .w n, .gpr .w m, .gpr .x a],
       goName := some "UMADDL", goOrd := some [2, 3, 1, 0] }]
  | .umull d n m => [uf "umull" [.gpr .x d, .gpr .w n, .gpr .w m]]
  | .clz sz d n => [gf sz "clz" [.gpr sz d, .gpr sz n]]
  | .rbit sz d n => [gf sz "rbit" [.gpr sz d, .gpr sz n]]
  | .rev32 d n => [{ mnem := "rev", ops := [.gpr .w d, .gpr .w n], goName := some "REVW" }]
  | .rev d n => [{ mnem := "rev", ops := [.gpr .x d, .gpr .x n], goName := some "REV" }]
  | .movz sz d imm hw => [wideForm "MOVZ" sz d imm hw]
  | .movn sz d imm hw => [wideForm "MOVN" sz d imm hw]
  | .movk sz d imm hw => [wideForm "MOVK" sz d imm hw]
  | .ldr sz t n off =>
    [{ mnem := "ldr", ops := [.gpr sz t, .mem n off],
       goName := some (match sz with | .x => "MOVD" | .w => "MOVWU") }]
  | .str sz t n off =>
    [stF "str" [.gpr sz t, .mem n off] (match sz with | .x => "MOVD" | .w => "MOVW")]
  | .ldrb t n off => [{ mnem := "ldrb", ops := [.gpr .w t, .mem n off], goName := some "MOVBU" }]
  | .strb t n off => [stF "strb" [.gpr .w t, .mem n off] "MOVB"]
  -- Go's assembler refuses a pair whose two registers are one.
  | .ldp t1 t2 n off =>
    [{ mnem := "ldp", ops := [.pair (.gpr .x t1) (.gpr .x t2), .mem n off],
       goName := if t1 == t2 then none else some "LDP" }]
  | .stp t1 t2 n off =>
    [stF "stp" [.pair (.gpr .x t1) (.gpr .x t2), .mem n off] "STP"]
  | .ldrSp t off => [{ mnem := "ldr", ops := [.gpr .x t, .spMem off], goName := some "MOVD" }]
  | .strSp t off => [stF "str" [.gpr .x t, .spMem off] "MOVD"]
  | .addSp d imm => [{ mnem := "add", ops := [.gpr .x d, .sp, .imm imm], goName := some "ADD" }]
  | .alloc bytes =>
    (frameSteps probeStep bytes).flatMap fun b =>
      [xf "sub" [.sp, .sp, .imm b], xf "ldr" [.raw "xzr" "", .raw "[sp]" ""]]
  | .free bytes => (freeParts bytes).map fun b => xf "add" [.sp, .sp, .imm b]
  | .allocDyn r tmp _ =>
    let t := Opd.gpr .x tmp
    [xf "mov" [t, .sp], xf "sub" [t, t, .gpr .x r], xf "add" [t, t, .imm (probeStep - 16)],
     xf "b" [.raw "5f" ""], xf "4:" [], xf "sub" [.sp, .sp, .imm probeStep],
     xf "ldr" [.raw "xzr" "", .raw "[sp]" ""], xf "5:" [], xf "cmp" [.sp, t],
     xf "b.hi" [.raw "4b" ""], xf "sub" [.sp, t, .imm probeStep], xf "add" [t, .sp, .gpr .x r],
     xf "add" [t, t, .imm 16], xf "str" [t, .raw "[sp]" ""]]
  | .freeDyn tmp => [xf "ldr" [.gpr .x tmp, .raw "[sp]" ""], xf "mov" [.sp, .gpr .x tmp]]
  | .vop op => [VOp.form op]
  | .ldrq t n off => [{ mnem := "ldr", ops := [.freg t, .mem n off], goName := some "FMOVQ" }]
  | .ldrqTbl t n off .. => [{ mnem := "ldr", ops := [.freg t, .mem n off], goName := some "FMOVQ" }]
  | .ldrTbl sz t n off .. =>
    [{ mnem := "ldr", ops := [.gpr sz t, .mem n off],
       goName := some (match sz with | .x => "MOVD" | .w => "MOVWU") }]
  | .strq t n off => [stF "str" [.freg t, .mem n off] "FMOVQ"]
  | .ldpq t1 t2 n off =>
    [{ mnem := "ldp", ops := [.pair (.freg t1) (.freg t2), .mem n off],
       goName := if t1 == t2 then none else some "FLDPQ" }]
  | .stpq t1 t2 n off =>
    [stF "stp" [.pair (.freg t1) (.freg t2), .mem n off] "FSTPQ"]
  -- Go's `umov` is `VMOV` (`cmd/internal/obj/arm64/doc.go`).
  | .umov .w d n i => [{ mnem := "umov", ops := [.gpr .w d, .elem n 's' i], goName := some "VMOV" }]
  | .umov .x d n i => [{ mnem := "umov", ops := [.gpr .x d, .elem n 'd' i], goName := some "VMOV" }]
  | .mrsDit t => [xf "mrs" [.gpr .x t, .raw "DIT" "DIT"]]
  | .msrDitImm on => [xf "msr" [.raw "DIT" "DIT", .imm on.toNat]]
  | .barrier .dsbSy => [{ mnem := "dsb", ops := [.raw "sy" "$15"], goName := some "DSB" }]
  | .barrier .isb => [{ mnem := "isb", ops := [.raw "" "$15"], goName := some "ISB" }]
  | .barrier .sb => [xf "sb" []]
  | .push r => [xf "str" [.gpr .x r, .raw "[sp, #-16]!" ""]]
  | .pop r => [xf "ldr" [.gpr .x r, .raw "[sp], #16" ""]]
  | .pushPair t1 t2 bytes =>
    [xf "stp" [.pair (.gpr .x t1) (.gpr .x t2), .raw s!"[sp, #-{bytes}]!" ""]]
  | .popPair t1 t2 bytes =>
    [xf "ldp" [.pair (.gpr .x t1) (.gpr .x t2), .raw s!"[sp], #{bytes}" ""]]
  | .align k => [xf ".p2align" [.raw (toString k) ""]]

/-- The Arm text of each line of an instruction (`Form.arm` of `Instr.forms`). -/
def Instr.asm (i : Instr) : List String := i.forms.map Form.arm

/-- Whether a line of an instruction's text is a label or a branch, which
only `allocDyn`'s loop has: text, with no word (`Instr.encode`), which the
assembler lays out (as `Printer.lower`'s, with labels of their own, `4` and
`5`). -/
def Instr.textOnly (t : String) : Bool :=
  t.endsWith ":" || t.startsWith "b " || t.startsWith "b."

/-- The lines of an instruction: each of its instructions' text (`asm`) as a
comment, then that instruction's word (`encode`), but a label or branch
(`textOnly`), its text; its text if it has no encoding (`align`, `adrSym`,
printed by `symLines`, or an instruction that `unencodable` reports, which
the emitter refuses). -/
def Instr.code (i : Instr) : List String :=
  match i.encode with
  | some ws => go i.asm ws
  | none => i.asm
where
  go : List String → List Nat → List String
    | [], _ => []
    | t :: ts, ws =>
      if Instr.textOnly t then t :: go ts ws
      else match ws with
        | w :: ws => s!"// {t}" :: instLine w :: go ts ws
        | [] => [t]

def printer : Printer isa where
  instr i := i.code.map .text
  branch c l := match c with
    | .zero sz r => [.text s!"cbz {r.name sz}, {l}"]
    | .nonzero sz r => [.text s!"cbnz {r.name sz}, {l}"]
  jump l := s!"b {l}"
  ret := [.text "// ret", .text (instLine retWord)]
  call := "bl"
  -- The static's page and offset, in the syntax of the object format
  -- (`TCB/Rust.lean`); `asm` gives ELF's, for reading.
  symLines
    | .adrSym d name => some [.sym s!"adrp {d.name .x}, " .page name,
        .sym s!"add {d.name .x}, {d.name .x}, " .pageOff name]
    | _ => none
  tables
    | .ldrqTbl _ _ _ name ws => [(name, ws)]
    | .ldrTbl _ _ _ _ name ws => [(name, ws)]
    | _ => []
  /- Every function starts on a 64-byte boundary, a cache line, and so on
  the 32-byte boundaries the Arm Neoverse N1 Software Optimization Guide
  (§4.8, "Branch instruction alignment") recommends for subroutine entry
  points, for the fetch after the branch to them. So where a function's
  code, and its loops, lie relative to the fetch blocks and cache lines is
  fixed by the function alone: a change to other code cannot move them,
  and with them its performance. -/
  funcAlign := [".p2align 6"]
  unencodable
    | .align k =>
      if k ∈ [4, 5, 6] then none else some s!"`.p2align {k}`: only 4, 5 and 6 are allowed"
    | .adrSym .. => none
    | i => match i.encode with
      | none => some "an operand does not fit its field"
      | some ws => if (i.asm.filter (!Instr.textOnly ·)).length == ws.length then none
        else some "its text and its encoding have different numbers of instructions"

/-- What the emitter needs of the target (`Emitter`): its printer, its Rust `cfg`
and ABI string, and how documentation names its calling convention's
argument area and reserved memory (`abi`'s `argArea` and `reserved`). Every
artifact of the target is emitted with it (`Emit.driver`). -/
def emitter : Emitter isa where
  printer := printer
  -- `aarch64_be` targets are big-endian, and ILP32 ones (`aarch64-unknown-linux-gnu_ilp32`)
  -- have 32-bit pointers. The model's baseline includes AdvSIMD (NEON: see
  -- `Instr.requires`), which `aarch64-unknown-none-softfloat` turns off.
  rustCfg := "all(target_arch = \"aarch64\", target_endian = \"little\", \
    target_pointer_width = \"64\", target_feature = \"neon\")"
  rustAbi := "C"
  argAreaDoc ws := if ws.length - argRegs.length = 0 then none else
    some ("the arguments on the stack", false)
  reservedDoc n := if n = 0 then none else some s!"the {n} bytes of stack below the stack pointer"
  callBytes := 0
  frameBytes
    | .push _ => 16
    | .pushPair _ _ bytes | .alloc bytes => bytes
    | .allocDyn _ _ max => max + 16
    | _ => 0
  frameAccesses
    | .push _ | .pushPair .. => [0]
    | .alloc bytes => stepOffsets (frameSteps probeStep bytes)
    | .allocDyn _ _ max => stepOffsets (loopSteps probeStep (max + 16))
    | _ => []

end VG.AArch64
