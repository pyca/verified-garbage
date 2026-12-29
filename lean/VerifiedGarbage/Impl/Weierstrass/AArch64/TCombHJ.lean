module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# Hamburg's signed comb with XYZZ additions, on AArch64: its steps

The steps of the signed comb with one XYZZ accumulator (`(X, Y, ZZ)` in `A`, `ZZZ` in `D.x`) of
`TCombLoop.lean`, its digits and entries those of `Impl/Weierstrass/AArch64/TCombGeneral.lean`:
each entry (affine) is added in place by the incomplete mixed addition (`maddZIP`, madd-2008-s,
any `a`), and a round starts by doubling the accumulator (`dblZAIP`, dbl-2008-s-1, `a` at `S.a`). The mixed addition fails for `A = O` and for
equal points, which the caller's scalars rule out. At the end, `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in
homogeneous coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The accumulator's `ZZZ`: `D.x`, which nothing else of the comb writes. -/
def zzz : Nat := K.D.x

end VG.Impl.Weierstrass.AArch64.TCombCfg
