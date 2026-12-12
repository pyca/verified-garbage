module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHC
public import VerifiedGarbage.Impl.Weierstrass.DblAny

/-!
# Hamburg's signed comb with one accumulator and a narrower top comb, on 32-bit ARM

`TCombCfg.combS`'s comb (`TCombH.lean`) of two rounds over `N = 2 (w J + w')`
bits of `B` (`Proof/Weierstrass/HambShort.lean`): in each round, `J` combs of
`w` teeth from bit `0` up, then a top comb of `w'` teeth, so that `N` can be
the bit length of the group's order. One Jacobian accumulator, in the point
functions' `P`: round `1`'s top comb is loaded, its other combs added in place
from `J - 1` down by the incomplete mixed addition, then `P` doubled in place,
then round `0`'s combs added the same way, its top comb first.

The top comb is comb `J` of `w'` teeth (`topK`) of the bits from
`2 J (w - w')`, so that the counter `r11 = J + 2²² i` places its teeth at bit
`2 w J` of `B`; its row of `2^(w' - 1)` entries follows the `J` rows of
`2^(w - 1)` in the same table, at the byte offset `16 n 2^(w - 1) J`, which its
selection (`selectSetupT`) adds to the table's address as a constant.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- The top comb: `w'` teeth, read as comb `J` (its teeth from `2 w' J`, at
`hb + 2 J (w - w')`), the same table and slots. -/
def topK (w' : Nat) : TCombCfg := { K with w := w', J := K.J + 1 }

/-- `selectSetup` of the row at the byte offset `off` of the table: `r8` its
address, `Q.x = Q.y = 0`, `r7 = 1`. -/
def selectSetupT (off : Nat) : List Instr :=
  [.adrSym .r8 K.tsym] ++ movImm off ++ [.dp .add .r8 .r8 (.reg .r4)] ++
    setConst K.L.M.n K.Q.x 0 ++ setConst K.L.M.n K.Q.y 0 ++ [.mov .r7 (.imm 1)]

/-- `select` of the row at the byte offset `off`. -/
def selectT (off : Nat) : Prog isa :=
  .seq (.block (K.selectSetupT off)) (.seq (.loop (.block K.selectBody) .ne) (.block K.selectTail))

/-- `hentry` of the row at the byte offset `off`. -/
def hentryT (hb s off : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s)) <| .seq (K.selectT off) <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMask hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- The top comb's row: past the `J` rows of `2^(w - 1)` entries. -/
def topOff : Nat := 16 * K.L.M.n * K.H * K.J

/-- `Z` for round `1`: whether `r11 = J + 2²²`, through `r4`. -/
def topFirst : List Instr :=
  [.mov .r4 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r4 .r4 (.imm (BitVec.ofNat 32 K.J)), .cmp .r11 (.reg .r4)]

/-- Round `i`'s top comb (`r11 = J + 2²² i`): its signed entry to `Q`, loaded
to `P` in round `1`, else added to it in place. -/
def topSS (hb w' : Nat) : Prog isa :=
  .seq ((K.topK w').hentryT (hb + 2 * K.J * (K.w - w')) 2 K.topOff) <| .seq (.block K.topFirst) <|
  .ite .eq (.block (copyPt K.L.M.n K.P K.Q)) (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u)

/-- Whether the round, in `r11`'s top bits, would not wrap out of a row's
offset `16 n H r11` (rows of a length not a multiple of `2¹⁰` bytes, as five
words' of `32` entries): then the selection reads the row from `r6`. -/
def rowR : Bool := 16 * K.L.M.n * K.H * 4194304 % 4294967296 != 0

/-- Comb `c`'s signed entry to `Q`, from `r11 = c + 2²² i`: its row from `r11`,
or for `rowR` from `r6 = r11 mod 256` (`hentryR`). -/
def entrySS (hb : Nat) : Prog isa :=
  if K.rowR then .seq (.block [.dp .and .r6 .r11 (.imm 255)]) (K.hentryR hb 2) else K.hentry hb 2

/-- Comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, its signed
entry added to `P` in place, and `Z` for `c = 0`. -/
def stepSS (hb : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.entrySS hb) <|
  .seq (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u) (.block hlast)

/-- `P = 2 P` in place, by the form `f`: for `a = -3` (`.m3`) `dblJMulT`
(`vg_<curve>_point_jdbl`), else the doubling for any `a`, `dblJAIP`
(`vg_<curve>_point_jdbla`), which reads `a` from the point functions' slot. -/
def dblOf (f : CombForm) : Prog isa :=
  match f with
  | .m3 => opsCall K.F "jdbl" (dblJMulT sId pId) K.u
  | _ => opsCall K.F "jdbla" (dblJAIP sId pId) K.u

/-- Round `i` (`r11 = J + 2²² i`): its top comb, its combs from `J - 1` down,
then for round `1` `P` doubled and `r11 = J`, and `Z` for round `0`. -/
def roundSS (hb w' : Nat) (f : CombForm) : Prog isa :=
  .seq (K.topSS hb w') <| .seq (.loop (K.stepSS hb) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq (K.dblOf f) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- The comb: the point functions' constants, round `1`, then round `0`, then
`R = P` in homogeneous coordinates. -/
def combSS (hb w' : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 4194304)),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) <|
  .seq (.loop (K.roundSS hb w' f) .ne) <|
  .seq (opsCall K.F "jtoh" (jtohIP sId pId) K.u) (.block (copyPt K.L.M.n K.L.R K.P))

end TCombCfg

end VG.Impl.Weierstrass.Arm
