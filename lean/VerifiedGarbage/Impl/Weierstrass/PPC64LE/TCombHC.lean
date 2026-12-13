module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombHI

/-!
# Hamburg's signed comb with the top combs undoubled, on PPC64LE

`TCombH.lean`'s `combB` and `TCombHI.lean`'s `combBI` (one Jacobian
accumulator `A` for every comb but the top one of its round, another, `T`,
for the top combs), but `T` is never doubled: round `i`'s top entry is read,
already `2^i` times comb `J - 1`'s, from the table's row `J - 1 + i`
(`Impl/<curve>/HComb4Table.lean`'s `hcomb4S` after the combs' rows), and
added to `T` in place, so that `T` is `Σ 2^i` of the top digits, which is
what the doublings of `combB` make of it. Only `A` is doubled between the
rounds.

The selection reads the row from `r12` (`selectR`), which each step sets
first (`hrow`): `c` for comb `c`, `J - 1 + i` for the top comb of round `i`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `hentry`, from the row in `r12`. -/
def hentryR (hb s i : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s i)) <| .seq (K.selectR .r12) <|
  .seq (subCall K.F K.neg K.zero K.Q.y) <|
  .seq (.block (K.hsignMask hb s i)) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))

/-- `hentryR` of round `r30 - 1` (`hentry30`, from the row in `r12`). -/
def hentryR30 (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigitR hb s)) <| .seq (K.selectR .r12) <|
  .seq (subCall K.F K.neg K.zero K.Q.y) <|
  .seq (.block (K.hsignMaskR hb s)) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))

/-- The row of comb `c = r31` in round `i` to `r12`: `J - 1 + i` for the top
comb, else `c`, through `r6`. -/
def hrow (i : Nat) : Prog isa :=
  .seq (.block (cIs (K.J - 1))) <|
    .ite (.zero .d .r6) (.block [.li .r12 (K.J - 1 + i)]) (.block [.addi .r12 .r31 0])

/-- `stepB`, the entry from its row (`hrow`). -/
def stepC (hb s i : Nat) (fst : Bool) : Prog isa :=
  .seq (K.hrow i) <| .seq (K.hentryR hb s i) <| .seq (.block (cIs (K.J - 1))) <|
  .seq (.ite (.zero .d .r6)
    (if fst then .block (copyPt K.L.M.n K.O K.Q) else opsCall K.F "jmadd_o" (jmaddIP sId oId qId))
    (if fst then .ite (.zero .d .r31) (.block (copyPt K.L.M.n K.P K.Q)) (opsCall K.F "jmadd" (jmaddIP sId pId qId))
      else opsCall K.F "jmadd" (jmaddIP sId pId qId))) <|
  .block (cNext K.J)

/-- Round `i`: `A` doubled but before the first round, `s - 1`; then its
combs from `r31 = 0` up (`stepC`). -/
def roundC (hb s i : Nat) : Prog isa :=
  .seq (if i + 1 = s then .block [] else opsCall K.F "jdbl" (dblJMulT sId pId)) <|
  .seq (.block [.li .r31 0]) <|
    .loop (K.stepC hb s i (decide (i + 1 = s))) (.nonzero .d .r6)

/-- The rounds `i - 1` down to `0`. -/
def roundsC (hb s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.roundC hb s i) (roundsC hb s i)

/-- Hamburg's signed comb with the top combs undoubled, by the form `f`
(`a = -3`): `a` and `3b` (`b`, `bm`) to the point functions' slots, the
rounds `s - 1` down to `0` (`roundC`), then `R = A + T` (`sumB`). -/
def combC (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm)) <| .seq (K.roundsC hb s s) (K.sumB f)

/-- `stepC` with the formulas inlined (`stepBI`'s): `T` in the ladder's `R`,
`A` at `A`. -/
def stepCI (hb s i : Nat) (fst : Bool) (A : Pt) : Prog isa :=
  .seq (K.hrow i) <| .seq (K.hentryR hb s i) <| .seq (.block (cIs (K.J - 1))) <|
  .seq (.ite (.zero .d .r6)
    (if fst then .block (copyPt K.L.M.n K.L.R K.Q) else fprog K.F (jmaddIP K.L.S K.L.R K.Q))
    (if fst then .ite (.zero .d .r31) (.block (copyPt K.L.M.n A K.Q)) (fprog K.F (jmaddIP K.L.S A K.Q))
      else fprog K.F (jmaddIP K.L.S A K.Q))) <|
  .block (cNext K.J)

/-- `roundC` with the formulas inlined: only `A` doubled, in place. -/
def roundCI (hb s i : Nat) (A : Pt) : Prog isa :=
  .seq (if i + 1 = s then .block [] else fprog K.F (dblJMulT K.L.S A)) <|
  .seq (.block [.li .r31 0]) <|
    .loop (K.stepCI hb s i (decide (i + 1 = s)) A) (.nonzero .d .r6)

/-- The rounds `i - 1` down to `0`. -/
def roundsCI (hb s : Nat) (A : Pt) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.roundCI hb s i A) (roundsCI hb s A i)

/-- `combBI` with the top combs undoubled (`roundCI`). -/
def combCI (hb s : Nat) (f : CombForm) (bAt bm : Nat) (A : Pt) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm)) <| .seq (K.roundsCI hb s A s) <|
  .seq (fprog K.F (jtohIP K.L.S A ++ jtohIP K.L.S K.L.R ++ f.ops false (K.formSI f bAt) A K.L.R K.L.D))
    (.block (copyPt K.L.M.n K.L.R K.L.D))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
