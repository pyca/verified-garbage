module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombI

/-!
# Hamburg's signed comb, with the addition inlined, on PPC64LE

Hamburg's comb of `Impl/Weierstrass/PPC64LE/TCombH.lean` (its digits, entry
and sign, over the bits of `B` at `hb` from `r3`) for curves whose
coordinates do not fit the point functions' slots (more than 6 words), as
`Impl/Weierstrass/PPC64LE/TCombI.lean` adds: the entry selected to three of
the ladder's slots (`qBase`), and `R = R + Q` by the complete addition
(Algorithm 1 of Renes, Costello and Batina, `rcb`) inlined into the ladder's
`D`, then copied to `R` (`addFI`), by the curve's `CombForm`: Algorithm 1
(`addI`), or for `a = -3` Algorithm 5 to add an entry, whose `Z` is one, and
Algorithm 4 to double, which read `b` (at `bAt`, which the comb writes
first) in place of `3b`. `R` is the entry of the last comb of round `s - 1`,
then the others are added, from the last down (`stepHI`), and each later
round adds its combs' entries to `R` doubled (`dblHI`: `Q = R`, then
`R + Q`). `a` and `3b` are the ladder's, which the setup writes.

The only branches are on counters, and every address is `r3` plus a constant
and a public counter, or the table's address plus one: only the pointers may
affect timing.
-/

-- separate module: only the comb of the curves of more than 6 words uses it.

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- The slots of the form `f`'s addition: the ladder's, but for `a = -3`
(`CombForm.m3`), `b` (in Montgomery's form) at `bAt` in place of `3b`. -/
def formSI (f : CombForm) (bAt : Nat) : RcbSlots :=
  match f with
  | .m3 => { K.L.S with b3 := bAt }
  | _ => K.L.S

/-- `R = R + Q` by the form `f`'s formula inlined (`Q` affine if `aff`) into
`D`, then `R = D`: `addI` for Algorithm 1. -/
def addFI (f : CombForm) (aff : Bool) (bAt : Nat) : Prog isa :=
  .seq (fprog K.F (f.ops aff (K.formSI f bAt) K.L.R K.Q K.L.D)) (.block (copyPt K.L.M.n K.L.R K.L.D))

/-- For `a = -3`, `b` (`bm`, in Montgomery's form) to `bAt`. -/
def formSetupI (f : CombForm) (bAt bm : Nat) : List Instr :=
  match f with
  | .m3 => setConst K.L.M.n bAt bm
  | _ => []

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `R`. -/
def stepHI (hb s i : Nat) (f : CombForm) (bAt : Nat) : Prog isa :=
  .seq (.block [decCounter]) (.seq (K.hentry hb s i) (K.addFI f true bAt))

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblHI (f : CombForm) (bAt : Nat) : Prog isa :=
  .seq (.block (copyPt K.L.M.n K.Q K.L.R)) (K.addFI f false bAt)

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J` combs of
the round from the last down (`stepHI`). -/
def roundsHI (hb s : Nat) (f : CombForm) (bAt : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.dblHI f bAt) <| .seq (.block [.li .r31 K.J]) <|
      .seq (.loop (K.stepHI hb s i f bAt) more) (roundsHI hb s f bAt i)

/-- Hamburg's signed comb by the form `f`: for `a = -3`, `b` to `bAt`; `R`
the entry of comb `J - 1` of round `s - 1`, then the other combs of that
round, and the rounds below it. -/
def combHI (hb s : Nat) (f : CombForm) (bAt bm : Nat) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm ++ [.li .r31 (K.J - 1)])) <|
  .seq (K.hentry hb s (s - 1)) <|
  .seq (.block (copyPt K.L.M.n K.L.R K.Q)) <|
  .seq (.loop (K.stepHI hb s (s - 1) f bAt) more) (K.roundsHI hb s f bAt (s - 1))


/-! ## One Jacobian accumulator over the rounds

`combBI`: `TCombH.lean`'s `combB` for the comb with the formulas inlined.
The accumulator `A` (three slots `A`, apart from the ladder's) takes every
comb but the top one of its round, `R` the top combs; each comb but the
first of each is added in place by the incomplete mixed addition
(`jmaddIP`), both are doubled in place between rounds (`dblJMulT`, for
`a = -3`), and at the end both go to homogeneous coordinates in place
(`jtohIP`) and `D = A + R` by the form's complete addition, then `R = D`. -/

/-- Comb `c = r31` of round `i` (the first, `s - 1`, if `fst`): its signed
entry to `Q`; the top comb loaded to `R` in the first round, else added to
it; any other loaded to `A` for comb `0` of the first round, else added to
it; then `r31 += 1`, and `r6 = r31 - J`. -/
def stepBI (hb s i : Nat) (fst : Bool) (A : Pt) : Prog isa :=
  .seq (K.hentry hb s i) <| .seq (.block (cIs (K.J - 1))) <|
  .seq (.ite (.zero .d .r6)
    (if fst then .block (copyPt K.L.M.n K.L.R K.Q) else fprog K.F (jmaddIP K.L.S K.L.R K.Q))
    (if fst then .ite (.zero .d .r31) (.block (copyPt K.L.M.n A K.Q)) (fprog K.F (jmaddIP K.L.S A K.Q))
      else fprog K.F (jmaddIP K.L.S A K.Q))) <|
  .block (cNext K.J)

/-- Round `i`: `A` and `R` doubled in place but before the first round,
`s - 1`; then its combs from `r31 = 0` up (`stepBI`). -/
def roundBI (hb s i : Nat) (A : Pt) : Prog isa :=
  .seq (if i + 1 = s then .block [] else fprog K.F (dblJMulT K.L.S A ++ dblJMulT K.L.S K.L.R)) <|
  .seq (.block [.li .r31 0]) <|
    .loop (K.stepBI hb s i (decide (i + 1 = s)) A) (.nonzero .d .r6)

/-- The rounds `i - 1` down to `0`. -/
def roundsBI (hb s : Nat) (A : Pt) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.roundBI hb s i A) (roundsBI hb s A i)

/-- Hamburg's signed comb with the formulas inlined and one Jacobian
accumulator `A`, by the form `f` (`a = -3`): `b` to `bAt`, the rounds
`s - 1` down to `0` (`roundBI`), then both accumulators to homogeneous
coordinates, `D = A + R`, and `R = D`. -/
def combBI (hb s : Nat) (f : CombForm) (bAt bm : Nat) (A : Pt) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm)) <| .seq (K.roundsBI hb s A s) <|
  .seq (fprog K.F (jtohIP K.L.S A ++ jtohIP K.L.S K.L.R ++ f.ops false (K.formSI f bAt) A K.L.R K.L.D))
    (.block (copyPt K.L.M.n K.L.R K.L.D))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
