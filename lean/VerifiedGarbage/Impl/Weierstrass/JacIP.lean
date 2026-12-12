module

public import VerifiedGarbage.Impl.Weierstrass.Slots

/-!
# The Jacobian formulas of Hamburg's comb, in place

The incomplete mixed addition and the conversion to homogeneous coordinates
that every target's signed comb with one Jacobian accumulator runs on a
point in place (`Impl/Weierstrass/<ISA>/TCombH.lean`), with the in-place
doubling `dblJMulT` (`Impl/Weierstrass/JacMul.lean`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `p = p + q` in place, for a Jacobian `p` and an affine `q`: `maddJ`'s
formula, incomplete. -/
def jmaddIP (S : RcbSlots) (p q : Pt) : List FOp :=
  [.mul S.t0 p.z p.z, .mul S.t3 q.x S.t0, .mul S.t5 q.y p.z, .mul S.t5 S.t5 S.t0,
    .sub S.t3 S.t3 p.x, .sub S.t5 S.t5 p.y, .mul S.t0 S.t3 S.t3, .mul S.t1 S.t0 S.t3,
    .mul S.t2 p.x S.t0, .mul S.t4 p.y S.t1, .mul p.z p.z S.t3, .mul p.x S.t5 S.t5,
    .sub p.x p.x S.t1, .sub p.x p.x S.t2, .sub p.x p.x S.t2, .sub p.y S.t2 p.x,
    .mul p.y S.t5 p.y, .sub p.y p.y S.t4]

/-- The Jacobian `p` in homogeneous coordinates in place, `(X Z, Y, Z³)`. -/
def jtohIP (S : RcbSlots) (p : Pt) : List FOp :=
  [.mul S.t0 p.z p.z, .mul p.x p.x p.z, .mul p.z S.t0 p.z]

end VG.Impl.Weierstrass
