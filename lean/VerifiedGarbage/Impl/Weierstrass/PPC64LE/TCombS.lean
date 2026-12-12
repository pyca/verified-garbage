module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHC

/-!
# Hamburg's signed comb with one accumulator and a narrower top comb, on PPC64LE

Two rounds of Hamburg's comb (`Proof/Weierstrass/HambShort.lean`) over the
`N = 2 (w J + w')` bits of `B`: in each round, `J` combs of `w` teeth from bit
`0` up, then a top comb of `w'` teeth, so that `N` is the bit length of the
group's order and #7268's single-accumulator bound holds. One Jacobian
accumulator, in the point functions' `P`, for every comb: round `1`'s top
comb is loaded, then its other combs from `J - 1` down to `0` are added in
place by the incomplete mixed addition (`vg_<curve>_point_jmadd`), then `P`
is doubled in place by the doubling for any `a` (`dblJAIP`, dbl-2007-bl,
`vg_<curve>_point_jdbla`), then round `0`'s combs are added the same way, its
top comb first. Every addition but the very last is exact
(`gamb_r1`, `gamb_r0`); the last fails only for two scalars, which the caller
sets apart. At the end `P` goes to homogeneous coordinates in place
(`vg_<curve>_point_jtoh`) and to `R`.

The top comb's row follows the `J` rows of `w` teeth in the same table: it is
row `J 2^(w - w')` in rows of `2^(w' - 1)` entries, which the selection reads
from `r12` (`hentryR` of the comb of `w'` teeth, at bit `2 w J` of `B`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `p = 2 p` in place for a Jacobian `p`, on a curve of any `a` (in `S.a`):
dbl-2007-bl's `M = 3X² + aZ⁴`, `S = 4XY²`, `X' = M² - 2S`,
`Y' = M (S - X') - 8Y⁴`, `Z' = 2YZ`. -/
def dblJAIP (S : RcbSlots) (p : Pt) : List FOp :=
  [.mul S.t0 p.x p.x, .mul S.t1 p.y p.y, .mul S.t2 p.z p.z, .mul S.t2 S.t2 S.t2,
    .mul S.t2 S.a S.t2, .add S.t3 S.t0 S.t0, .add S.t0 S.t3 S.t0, .add S.t0 S.t0 S.t2,
    .mul S.t3 p.x S.t1, .add S.t3 S.t3 S.t3, .add S.t3 S.t3 S.t3, .mul p.z p.y p.z,
    .add p.z p.z p.z, .mul S.t4 S.t1 S.t1, .add S.t4 S.t4 S.t4, .add S.t4 S.t4 S.t4,
    .add S.t4 S.t4 S.t4, .mul p.x S.t0 S.t0, .sub p.x p.x S.t3, .sub p.x p.x S.t3,
    .sub S.t5 S.t3 p.x, .mul p.y S.t0 S.t5, .sub p.y p.y S.t4]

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
row in `r12`, `r31 = 0`), loaded to `P` in the first round, else added to it
in place. -/
def topS (hb w' i : Nat) (fst : Bool) : Prog isa :=
  .seq (.block [.li .r31 0, .li .r12 (K.topRow w')]) <|
  .seq ((K.topK w').hentryR (hb + 2 * K.w * K.J) 2 i) <|
    if fst then .block (copyPt K.L.M.n K.P K.Q) else opsCall K.F "jmadd" (jmaddIP sId pId qId)

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `P` in
place. -/
def stepS (hb i : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb 2 i) (opsCall K.F "jmadd" (jmaddIP sId pId qId))

/-- Round `i`: its top comb, then combs `J - 1` down to `0`. -/
def roundS (hb w' i : Nat) (fst : Bool) : Prog isa :=
  .seq (K.topS hb w' i fst) <| .seq (.block [.li .r31 K.J]) (.loop (K.stepS hb i) more)

/-- `r9` the bitwise or of the `k` words at `o` (`r9 = 0` exactly when they
are all zero), through `r5`. -/
def orWords (o : Nat) : Nat → List Instr
  | 0 => [.li .r9 0]
  | k + 1 => orWords o k ++ [.load .d .r5 wb (o + 8 * k), .logic .or .r9 .r9 .r5]

/-- `r9 = (r9 >> 1) | (r9 & 1)`: below `2^63`, and zero exactly when `r9` was,
through `r6`. -/
def halve : List Instr := [.lsl .r6 .r9 63, .lsr .d .r6 .r6 63, .lsr .d .r9 .r9 1, .logic .or .r9 .r9 .r6]

/-- `R = (0 : 1 : 0)` if its `Z` is zero (the sum was `O`, whose Jacobian
`Z` is zero), with `1` from `Q`'s `Z` (an entry's, Montgomery's one). -/
def zeroFix : List Instr :=
  orWords K.L.R.z K.L.M.n ++ halve ++ [.li .r7 0] ++ eqMask .r7 ++ sel K.L.M.n K.L.R.x K.L.R.x K.zero ++
    sel K.L.M.n K.L.R.y K.L.R.y K.Q.z ++ sel K.L.M.n K.L.R.z K.L.R.z K.zero

/-- The comb: `a` and `3b` to the point functions' slots, round `1`, `P`
doubled in place, round `0`, then `R = P` in homogeneous coordinates, or
`(0 : 1 : 0)` for `O`. -/
def combS (hb w' : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L)) <| .seq (K.roundS hb w' 1 true) <|
  .seq (opsCall K.F "jdbla" (dblJAIP sId pId)) <| .seq (K.roundS hb w' 0 false) <|
  .seq (opsCall K.F "jtoh" (jtohIP sId pId)) (.block (copyPt K.L.M.n K.L.R K.P ++ K.zeroFix))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
