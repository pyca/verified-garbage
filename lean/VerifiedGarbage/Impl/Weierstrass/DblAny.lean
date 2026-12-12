module

public import VerifiedGarbage.Impl.Weierstrass.Slots

/-! # The Jacobian doubling for any `a`, in place, on any target

`dblJAIP`, dbl-2007-bl as field operations on slots, which every target's
one-accumulator comb for a curve with `a ≠ -3` calls as its point function
`vg_<curve>_point_jdbla`.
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
