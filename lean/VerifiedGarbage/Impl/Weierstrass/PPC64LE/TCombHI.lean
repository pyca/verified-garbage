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
`D`, then copied to `R` (`addI`). `R` is the entry of the last comb of round
`s - 1`, then the others are added, from the last down (`stepHI`), and each
later round adds its combs' entries to `R` doubled (`dblHI`: `Q = R`, then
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

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `R`. -/
def stepHI (hb s i : Nat) : Prog isa :=
  .seq (.block [decCounter]) (.seq (K.hentry hb s i) K.addI)

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblHI : Prog isa := .seq (.block (copyPt K.L.M.n K.Q K.L.R)) K.addI

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J` combs of
the round from the last down (`stepHI`). -/
def roundsHI (hb s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHI <| .seq (.block [.li .r31 K.J]) <|
      .seq (.loop (K.stepHI hb s i) more) (roundsHI hb s i)

/-- Hamburg's signed comb: `R` the entry of comb `J - 1` of round `s - 1`,
then the other combs of that round, and the rounds below it. -/
def combHI (hb s : Nat) : Prog isa :=
  .seq (.block [.li .r31 (K.J - 1)]) <|
  .seq (K.hentry hb s (s - 1)) <|
  .seq (.block (copyPt K.L.M.n K.L.R K.Q)) <|
  .seq (.loop (K.stepHI hb s (s - 1)) more) (K.roundsHI hb s (s - 1))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
