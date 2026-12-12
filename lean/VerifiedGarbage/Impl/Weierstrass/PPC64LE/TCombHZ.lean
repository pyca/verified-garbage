module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombH
public import VerifiedGarbage.Impl.Weierstrass.Xyzz

/-!
# Hamburg's signed comb with XYZZ mixed additions and doublings, on PPC64LE

The signed comb of `Impl/Weierstrass/PPC64LE/TCombH.lean` (its digits, entry
and sign, over the bits of `B` at `hb` from `r3`: `J` combs of `w` teeth `s`
bits apart, in `s` rounds), for a curve with `a = -3`, with the formulas in
XYZZ coordinates of x86-64's (`Impl/Weierstrass/Xyzz.lean`) inlined
(`fprog`): the accumulator, the ladder's `R`, holds `(X, Y, ZZ)` and the slot `t5` its
`ZZZ`; each entry (affine) is added by the mixed addition (`maddZ`) into the
ladder's `D`, and each round but the first starts by doubling `R` (`dblZ`)
into `D`. Both write their `ZZZ` to the entry's `z` (`Q.z`, which the
mixed addition reads `R`'s `ZZZ` in place of), which is copied to `t5` with
`D` to `R` (`copyZ`). The mixed addition fails for
`R = O` and for equal points: with two rounds, the sums never are but at the
last addition, for two scalars (`Proof/Weierstrass/HambSafeTwo.lean`), whose
result the caller sets. At the end, `R = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in
projective coordinates (`outOpsZ`), which the caller gives `Y = 1` where
`Z = 0`.

The only branches are on counters, and every address is `r3` plus a constant
and a public counter, or the table's address plus one: only the pointers may
affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- The slots of the XYZZ formulas: the ladder's, but the entry's `z` for
the temporary `t5`, where they write the result's `ZZZ`, and zero for `a`
and `3b`, which they never read. -/
def SZ : RcbSlots := { K.L.S with t5 := K.Q.z, a := K.zero, b3 := K.zero }

/-- The entry, with `R`'s `ZZZ` (in `t5`) for its `z`. -/
def EZ : Pt := ⟨K.Q.x, K.Q.y, K.L.S.t5⟩

/-- `R`'s `ZZZ` (in `t5`) as the second point's `z` of the doubling. -/
def AZ : Pt := ⟨K.L.R.x, K.L.R.y, K.L.S.t5⟩

/-- `R = D` and `ZZZ = Q.z`. -/
def copyZ : List Instr := copyPt K.L.M.n K.L.R K.L.D ++ copy K.L.M.n K.L.S.t5 K.Q.z

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `R`
by the mixed addition into `D` (and `Q.z`), then `R = D` (and `ZZZ = Q.z`). -/
def stepZ (hb s i : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb s i) <|
  .seq (fprog K.F (maddZ K.SZ K.L.R K.EZ K.L.D)) (.block K.copyZ)

/-- `R = 2 R`: the doubling into `D` (and `Q.z`), then `R = D` (and `ZZZ = Q.z`). -/
def dblZP : Prog isa := .seq (fprog K.F (dblZ K.SZ K.L.R K.AZ K.L.D)) (.block K.copyZ)

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J` combs of
the round from the last down (`stepZ`). -/
def roundsZ (hb s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblZP <| .seq (.block [.li .r31 K.J]) <|
      .seq (.loop (K.stepZ hb s i) more) (roundsZ hb s i)

/-- `R = (X·ZZZ : Y·ZZ : ZZ·ZZZ)`. -/
def outOpsZ : List FOp :=
  [.mul K.L.R.x K.L.R.x K.L.S.t5, .mul K.L.R.y K.L.R.y K.L.R.z, .mul K.L.R.z K.L.R.z K.L.S.t5]

/-- The signed comb: `R` the entry of comb `J - 1` of round `s - 1` (affine,
so `ZZ = ZZZ = 1`), the other combs of that round added from the last down,
each later round adding its combs' entries to `R` doubled; then `R` in
projective coordinates by `outOpsZ`, after it. -/
def combZ (hb s : Nat) : Prog isa :=
  .seq (.block [.li .r31 (K.J - 1)]) <|
  .seq (K.hentry hb s (s - 1)) <|
  .seq (.block (copyPt K.L.M.n K.L.R K.Q ++ copy K.L.M.n K.L.S.t5 K.Q.z)) <|
  .seq (.loop (K.stepZ hb s (s - 1)) more) <|
  K.roundsZ hb s (s - 1)

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
