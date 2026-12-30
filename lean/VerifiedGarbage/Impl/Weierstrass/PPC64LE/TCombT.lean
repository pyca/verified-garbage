module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHC
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# Hamburg's signed comb of any number of rounds with a top comb, on PPC64LE

`combTL`: over the `N = st (w J + w')` bits of `B`, in each round `J` combs of `w` teeth from bit `0`
up, then a top comb of `w'` teeth, so that `N` is (close to) the bit length of the group's order.
One XYZZ accumulator `(X, Y, ZZ, ZZZ)`: each round doubles it (but in the first; `dblZAIP`,
dbl-2008-s-1, for any `a`), then adds the signed entry of the top comb, then those of the `J` combs,
from `J - 1` down, by the incomplete mixed addition (`maddZIP`, madd-2008-s); the first entry of all
is loaded (`ZZ = ZZZ = 1`). The rounds are one loop over `r30`, the round plus one, from `st` down.
At the end the accumulator goes to homogeneous coordinates in place (`ztohIP`) and to `R`. No addition
is of equal or opposite points, for the shapes that the kernel has checked
(`topCombOk`, `Proof/Weierstrass/HambTopComb.lean`).

The top comb's row follows the `J` rows of `w` teeth in the same table, which the selection reads in
rows of `2^(w' - 1)` entries.

`combTL` calls the point functions (`zmadd`, `zdbla`, `ztoh`); `combTI` is the same comb for
coordinates of more than 6 words, which do not fit them: the accumulator in three slots `A` and
`R`'s `z`, the formulas inlined.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- The top comb: `w'` teeth, the same table. -/
def topK (w' : Nat) : TCombCfg := { K with w := w', J := 1 }

/-- The top comb's row in the table, in rows of its own `2^(w' - 1)` entries: past the `J` rows of
`2^(w - 1)`, whose entries it divides. -/
def topRowT (w' : Nat) : Nat := K.J * K.H / 2 ^ (w' - 1)

/-- Round `r30 - 1`'s signed entry of the top comb, to `Q`: its bits from `hb + st w J`, its row in
`r12`, `r31 = 0`. -/
def entryTopT (hb w' st : Nat) : Prog isa :=
  .seq (.block [.li .r31 0, .li .r12 (K.topRowT w')]) ((K.topK w').hentryR30 (hb + K.w * st * K.J) st)

/-- A comb of `st` rounds as one loop over `r30`: `dbl` doubles the accumulator, `load` sets it to
the entry in `Q`, and `add` adds that entry. -/
def roundsT (hb w' st : Nat) (dbl load add : Prog isa) : Prog isa :=
  .seq (.block [.li .r30 st]) <|
  .loop (.seq (.block [.subi .r6 .r30 st]) <|
    .seq (.ite (.zero .d .r6) (.block []) dbl) <|
    .seq (K.entryTopT hb w' st) <|
    .seq (.block [.subi .r6 .r30 st]) <|
    .seq (.ite (.zero .d .r6) load add) <|
    .seq (.block [.li .r31 K.J]) <|
    .seq (.loop (.seq (.block [decCounter]) <| .seq (K.hentry30 hb st) add) more) <|
    .block [.subi .r30 .r30 1]) (.nonzero .d .r30)

/-- `R = (0 : 1 : 0)` if its `Z` is zero (the sum was `O`, whose Jacobian
`Z` is zero), with `1` from `Q`'s `Z` (an entry's, Montgomery's one): the
mask of a nonzero `Z` (`zMask`), and `R` kept under it. -/
def zeroFix : List Instr :=
  K.zMask ++ selPt K.L.M.n K.L.R ⟨K.zero, K.Q.z, K.zero⟩ K.L.R

/-- The comb by the point functions: `a` and `3b` (`b` for `a = -3`, `formSetup`) to their slots,
the rounds, with the accumulator in `P` and `O.z`, then `R = P` in homogeneous coordinates, or
`(0 : 1 : 0)` for `O`. -/
def combTL (hb w' st : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm)) <|
  .seq (K.roundsT hb w' st (opsCall K.F "zdbla" (dblZAIP sId pId oId.z))
    (.block (copyPt K.L.M.n K.P K.Q ++ copy K.L.M.n K.O.z K.Q.z))
    (opsCall K.F "zmadd" (maddZIP sId pId qId oId.z))) <|
  .seq (opsCall K.F "ztoh" (ztohIP pId oId.z)) (.block (copyPt K.L.M.n K.L.R K.P ++ K.zeroFix))

/-- The comb with the formulas inlined, the accumulator in `A` and `z`. -/
def combTI (hb w' st : Nat) (A : Pt) (z : Nat) : Prog isa :=
  .seq (K.roundsT hb w' st (fprog K.F (dblZAIP K.L.S A z))
    (.block (copyPt K.L.M.n A K.Q ++ copy K.L.M.n z K.Q.z)) (fprog K.F (maddZIP K.L.S A K.Q z))) <|
  .seq (fprog K.F (ztohIP A z)) (.block (copyPt K.L.M.n K.L.R A ++ K.zeroFix))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
