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
result the caller sets, and with P-521's three they never are
(`Proof/P521/HComb63Safe.lean`). At the end, `R = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in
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

/-- `R = 2 R`: the doubling into `D` (and `Q.z`), then `R = D` (and `ZZZ = Q.z`). -/
def dblZP : Prog isa := .seq (fprog K.F (dblZ K.SZ K.L.R K.AZ K.L.D)) (.block K.copyZ)

/-- `R = (X·ZZZ : Y·ZZ : ZZ·ZZZ)`. -/
def outOpsZ : List FOp :=
  [.mul K.L.R.x K.L.R.x K.L.S.t5, .mul K.L.R.y K.L.R.y K.L.R.z, .mul K.L.R.z K.L.R.z K.L.S.t5]

/-- Comb `r31 - 1` of round `r30 - 1`: `r31 -= 1`, its signed entry (`hentry30`) loaded to
`R` (and `ZZZ = Q.z`) if it is the first, comb `J - 1` of round `s - 1` (`r30 = s`, `r31 = J`
before the decrement), else added to `R` by the mixed addition into `D` (and `Q.z`), then
`R = D` (and `ZZZ = Q.z`). -/
def stepZ (hb s : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry30 hb s) <|
  .seq (.block [.subi .r6 .r30 s, .subi .r7 .r31 (K.J - 1), .logic .or .r6 .r6 .r7]) <|
  .ite (.zero .d .r6) (.block (copyPt K.L.M.n K.L.R K.Q ++ copy K.L.M.n K.L.S.t5 K.Q.z))
    (.seq (fprog K.F (maddZ K.SZ K.L.R K.EZ K.L.D)) (.block K.copyZ))

/-- Round `r30 - 1`: `R` doubled but in the first round (`r30 = s`), its `J` combs from the
last down (`stepZ`), then `r30 -= 1`. -/
def roundZ (hb s : Nat) : Prog isa :=
  .seq (.block [.subi .r6 .r30 s]) <|
  .seq (.ite (.zero .d .r6) (.block []) K.dblZP) <|
  .seq (.block [.li .r31 K.J]) <|
  .seq (.loop (K.stepZ hb s) more) <|
  .block [.subi .r30 .r30 1]

/-- The signed comb, its rounds one loop (`roundZ`, `r30` from `s` down to `1`): `R` the entry of
comb `J - 1` of round `s - 1` (affine, so `ZZ = ZZZ = 1`), the other combs of that round added
from the last down, each later round adding its combs' entries to `R` doubled; then `R` in
projective coordinates by `outOpsZ`, after it. -/
def combZ (hb s : Nat) : Prog isa :=
  .seq (.block [.li .r30 s]) (.loop (K.roundZ hb s) (.nonzero .d .r30))

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
