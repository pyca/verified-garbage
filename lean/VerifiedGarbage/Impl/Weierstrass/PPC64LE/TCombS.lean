module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHC
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombJ

/-!
# Hamburg's signed comb with one accumulator and a narrower top comb, on PPC64LE

Two rounds of Hamburg's comb (`Proof/Weierstrass/HambShort.lean`) over the
`N = 2 (w J + w')` bits of `B`: in each round, `J` combs of `w` teeth from bit
`0` up, then a top comb of `w'` teeth, so that `N` is the bit length of the
group's order and #7268's single-accumulator bound holds. One XYZZ
accumulator `(X, Y, ZZ, ZZZ)`, in the point functions' `P` and `O.z`, for
every comb: round `1`'s top comb is loaded (`ZZ = ZZZ = 1`), then its other
combs from `J - 1` down to `0` are added in place by the incomplete mixed
addition (`maddZIP`, madd-2008-s, `vg_<curve>_point_zmadd`), then the
accumulator is doubled in place by the doubling for any `a` (`dblZAIP`,
dbl-2008-s-1, `vg_<curve>_point_zdbla`), then round `0`'s combs are added the same way, its
top comb first. Every addition but the very last is exact
(`gamb_r1`, `gamb_r0`); the last is exact unless `k ≡ d (mod n)` for the
bottom comb's round-0 digit `d` (`gamb_last`), which the caller rules out. At the end `P` goes to homogeneous coordinates in place
(`ztohIP`, `vg_<curve>_point_ztoh`) and to `R`.

The top comb's row follows the `J` rows of `w` teeth in the same table: it is
row `J 2^(w - w')` in rows of `2^(w' - 1)` entries, which the selection reads
from `r12` (`hentryR` of the comb of `w'` teeth, at bit `2 w J` of `B`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `(p, zzz) = (p, zzz) + q` in place for an XYZZ `(p.x, p.y, p.z, zzz)` =
`(X, Y, ZZ, ZZZ)` and an affine `q`: madd-2008-s (`maddZF`), incomplete.
`P = x₂ ZZ - X`, `R = y₂ ZZZ - Y`, `PP = P²`, `PPP = P PP`, `Q = X PP`,
`X₃ = R² - PPP - 2Q`, `Y₃ = R (Q - X₃) - Y PPP`, `ZZ₃ = ZZ PP`,
`ZZZ₃ = ZZZ PPP`. -/
def maddZIP (S : RcbSlots) (p q : Pt) (zzz : Nat) : List FOp :=
  [.mul S.t0 q.x p.z, .mul S.t1 q.y zzz, .sub S.t0 S.t0 p.x, .sub S.t1 S.t1 p.y, .mul S.t2 S.t0 S.t0,
    .mul S.t3 S.t0 S.t2, .mul S.t4 p.x S.t2, .mul p.z p.z S.t2, .mul zzz zzz S.t3, .mul p.x S.t1 S.t1,
    .sub p.x p.x S.t3, .sub p.x p.x S.t4, .sub p.x p.x S.t4, .sub S.t4 S.t4 p.x, .mul S.t4 S.t1 S.t4,
    .mul S.t3 p.y S.t3, .sub p.y S.t4 S.t3]

/-- `(p, zzz) = 2 (p, zzz)` in place for an XYZZ point, on a curve of any `a`
(in `S.a`): dbl-2008-s-1 (`dblZFA`), `U = 2Y`, `V = U²`, `W = U V`,
`S = X V`, `M = 3X² + a ZZ²`, `X₃ = M² - 2S`, `Y₃ = M (S - X₃) - W Y`,
`ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZAIP (S : RcbSlots) (p : Pt) (zzz : Nat) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t5 S.t0 S.t1, .mul S.t2 S.t5 p.y, .mul zzz S.t5 zzz,
    .mul S.t3 p.x S.t1, .mul S.t4 p.x p.x, .add S.t0 S.t4 S.t4, .add S.t4 S.t0 S.t4, .mul S.t0 p.z p.z,
    .mul S.t0 S.a S.t0, .add S.t4 S.t4 S.t0, .mul p.z S.t1 p.z, .mul p.x S.t4 S.t4, .sub p.x p.x S.t3,
    .sub p.x p.x S.t3, .sub S.t3 S.t3 p.x, .mul S.t3 S.t4 S.t3, .sub p.y S.t3 S.t2]

/-- The XYZZ `(p, zzz)` in homogeneous coordinates in place,
`(X ZZZ, Y ZZ, ZZ ZZZ)`. -/
def ztohIP (p : Pt) (zzz : Nat) : List FOp := [.mul p.x p.x zzz, .mul p.y p.y p.z, .mul p.z p.z zzz]

end VG.Impl.Weierstrass

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- The top comb: `w'` teeth, the same table. -/
def topK (w' : Nat) : TCombCfg := { K with w := w', J := 1 }

/-- The top comb's row, in rows of `2^(w' - 1)` entries: past the `J` rows of
`2^(w - 1)`. -/
def topRow (w' : Nat) : Nat := K.J * 2 ^ (K.w - w')

/-- Round `i`'s top comb: its signed entry to `Q` (bits from `hb + 2 w J`, the
row in `r12`, `r31 = 0`), loaded to `P` in the first round, its `Z` (`1`) to
`O.z`, the accumulator's `ZZZ`, else added to it in place. -/
def topS (hb w' i : Nat) (fst : Bool) : Prog isa :=
  .seq (.block [.li .r31 0, .li .r12 (K.topRow w')]) <|
  .seq ((K.topK w').hentryR (hb + 2 * K.w * K.J) 2 i) <|
    if fst then .block (copyPt K.L.M.n K.P K.Q ++ copy K.L.M.n K.O.z K.Q.z)
    else opsCall K.F "zmadd" (maddZIP sId pId qId oId.z)

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `P` in
place. -/
def stepS (hb i : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb 2 i) (opsCall K.F "zmadd" (maddZIP sId pId qId oId.z))

/-- Round `i`: its top comb, then combs `J - 1` down to `0`. -/
def roundS (hb w' i : Nat) (fst : Bool) : Prog isa :=
  .seq (K.topS hb w' i fst) <| .seq (.block [.li .r31 K.J]) (.loop (K.stepS hb i) more)

/-- `R = (0 : 1 : 0)` if its `Z` is zero (the sum was `O`, whose Jacobian
`Z` is zero), with `1` from `Q`'s `Z` (an entry's, Montgomery's one): the
mask of a nonzero `Z` (`zMask`), and `R` kept under it. -/
def zeroFix : List Instr :=
  K.zMask ++ selPt K.L.M.n K.L.R ⟨K.zero, K.Q.z, K.zero⟩ K.L.R

/-- The comb: `a` and `3b` (`b` for `a = -3`, `formSetup`) to the point functions' slots, round `1`, the
accumulator doubled in place, round `0`, then `R = P` in homogeneous coordinates, or
`(0 : 1 : 0)` for `O`. -/
def combS (hb w' : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm)) <| .seq (K.roundS hb w' 1 true) <|
  .seq (opsCall K.F "zdbla" (dblZAIP sId pId oId.z)) <| .seq (K.roundS hb w' 0 false) <|
  .seq (opsCall K.F "ztoh" (ztohIP pId oId.z)) (.block (copyPt K.L.M.n K.L.R K.P ++ K.zeroFix))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
