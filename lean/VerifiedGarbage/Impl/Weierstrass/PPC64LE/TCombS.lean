module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHC
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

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

`combSI` is the same comb for coordinates of more than 6 words, which do not
fit the point functions: the accumulator in three slots `A` and `R`'s `z`, the
formulas inlined (`fprog`), the entry selected by `hentry`.
-/

@[expose] public section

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

/-! ## The rounds as one loop

`combSL` is `combS` with its two rounds one loop over `r30`, the round plus
one, from 2 down: each round doubles the accumulator but the first
(`r30 = 2`), then runs its top comb, which loads the entry into the
accumulator in the first round and adds it otherwise, and its full combs
from `J - 1` down. The digits read the round from `r30` (`hentry30`,
`hentryR30`), so the selection and the addition of an entry are emitted once
for the full combs and once for the top comb. -/

/-- Round `r30 - 1`'s top comb: its signed entry to `Q`, loaded to `P` (and
`Q`'s `Z` to `O.z`) in the first round (`r30 = 2`), else added to it. -/
def topSL (hb w' : Nat) : Prog isa :=
  .seq (.block [.li .r31 0, .li .r12 (K.topRow w')]) <|
  .seq ((K.topK w').hentryR30 (hb + 2 * K.w * K.J) 2) <|
  .seq (.block [.subi .r6 .r30 2]) <|
  .ite (.zero .d .r6) (.block (copyPt K.L.M.n K.P K.Q ++ copy K.L.M.n K.O.z K.Q.z))
    (opsCall K.F "zmadd" (maddZIP sId pId qId oId.z))

/-- Comb `r31 - 1` of round `r30 - 1`: `r31 -= 1`, its signed entry added to
`P` in place. -/
def stepSL (hb : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry30 hb 2) (opsCall K.F "zmadd" (maddZIP sId pId qId oId.z))

/-- Round `r30 - 1`: the accumulator doubled but in the first round, its top
comb, its combs `J - 1` down to `0`, then `r30 -= 1`. -/
def roundSL (hb w' : Nat) : Prog isa :=
  .seq (.block [.subi .r6 .r30 2]) <|
  .seq (.ite (.zero .d .r6) (.block []) (opsCall K.F "zdbla" (dblZAIP sId pId oId.z))) <|
  .seq (K.topSL hb w') <| .seq (.block [.li .r31 K.J]) <| .seq (.loop (K.stepSL hb) more) <|
  .block [.subi .r30 .r30 1]

/-- `combS`, its rounds one loop (`roundSL`, `r30` from 2 down to 1). -/
def combSL (hb w' : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.li .r30 2])) <|
  .seq (.loop (K.roundSL hb w') (.nonzero .d .r30)) <|
  .seq (opsCall K.F "ztoh" (ztohIP pId oId.z)) (.block (copyPt K.L.M.n K.L.R K.P ++ K.zeroFix))

/-! ## The formulas inlined

`combS` for curves whose coordinates do not fit the point functions' slots
(`TCombHI.lean`): the accumulator `(X, Y, ZZ)` in three slots `A` of the
caller's, its `ZZZ` in the slot `z`, the bits of `B` at `hb` (past the first
4096 bytes), and the additions, the doubling and the change of coordinates
inlined on the ladder's slots (`fprog`). -/

/-- Round `i`'s top comb: its signed entry to `Q`, loaded to `A` in the first
round, its `Z` (`1`) to `z`, else added to it in place. -/
def topSI (hb w' i : Nat) (fst : Bool) (A : Pt) (z : Nat) : Prog isa :=
  .seq (.block [.li .r31 0, .li .r12 (K.topRow w')]) <|
  .seq ((K.topK w').hentryR (hb + 2 * K.w * K.J) 2 i) <|
    if fst then .block (copyPt K.L.M.n A K.Q ++ copy K.L.M.n z K.Q.z)
    else fprog K.F (maddZIP K.L.S A K.Q z)

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `A` in
place. -/
def stepSI (hb i : Nat) (A : Pt) (z : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb 2 i) (fprog K.F (maddZIP K.L.S A K.Q z))

/-- Round `i`: its top comb, then combs `J - 1` down to `0`. -/
def roundSI (hb w' i : Nat) (fst : Bool) (A : Pt) (z : Nat) : Prog isa :=
  .seq (K.topSI hb w' i fst A z) <| .seq (.block [.li .r31 K.J]) (.loop (K.stepSI hb i A z) more)

/-- The comb inlined: round `1`, `A` doubled in place, round `0`, then `A` to
homogeneous coordinates in place, `R = A`, or `(0 : 1 : 0)` for `O`. -/
def combSI (hb w' : Nat) (A : Pt) (z : Nat) : Prog isa :=
  .seq (K.roundSI hb w' 1 true A z) <|
  .seq (fprog K.F (dblZAIP K.L.S A z)) <| .seq (K.roundSI hb w' 0 false A z) <|
  .seq (fprog K.F (ztohIP A z)) (.block (copyPt K.L.M.n K.L.R A ++ K.zeroFix))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
