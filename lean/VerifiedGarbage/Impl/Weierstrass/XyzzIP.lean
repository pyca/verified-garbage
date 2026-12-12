module

-- separate module: XYZZ formulas in place, on any target's slots, which each target's comb imports (one target's
-- module never imports another's).

public import VerifiedGarbage.Impl.Weierstrass.Slots

/-!
# XYZZ formulas in place

The mixed addition madd-2008-s (`maddZIP`), the doubling dbl-2008-s-1 for any
`a` (`dblZAIP`) and the conversion to homogeneous coordinates (`ztohIP`) of
an XYZZ point `(X, Y, ZZ, ZZZ)` held in a point's three slots and a fourth,
`zzz`, as lists of field operations (`FOp`) on any target's slots.
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `(p, zzz) = (p, zzz) + q` in place for an XYZZ `(p.x, p.y, p.z, zzz)` =
`(X, Y, ZZ, ZZZ)` and an affine `q`: madd-2008-s (`maddZF`), incomplete.
`P = x₂ ZZ - X`, `R = y₂ ZZZ - Y`, `PP = P²`, `PPP = P PP`, `Q = X PP`,
`X₃ = R² - PPP - 2Q`, `Y₃ = R (Q - X₃) - Y PPP`, `ZZ₃ = ZZ PP`,
`ZZZ₃ = ZZZ PPP`. -/
def maddZIP (S : RcbSlots) (p q : Pt) (zzz : Nat) : List FOp :=
  [.mul S.t0 q.x p.z, .mul S.t1 q.y zzz, .sub S.t0 S.t0 p.x, .sub S.t1 S.t1 p.y, .mul S.t2 S.t0 S.t0,
    .mul S.t3 S.t0 S.t2, .mul S.t4 p.x S.t2, .mul p.z p.z S.t2, .mul zzz zzz S.t3, .mul p.x S.t1 S.t1,
    .sub p.x p.x S.t3, .sub p.x p.x S.t4, .sub p.x p.x S.t4, .sub S.t4 S.t4 p.x, .mul S.t4 S.t1 S.t4,
    .mul S.t3 p.y S.t3, .sub p.y S.t4 S.t3]

/-- `(p, zzz) = 2 (p, zzz)` in place for an XYZZ point, on a curve of any `a`
(in `S.a`): dbl-2008-s-1 (`dblZFA`), `U = 2Y`, `V = U²`, `W = U V`,
`S = X V`, `M = 3X² + a ZZ²`, `X₃ = M² - 2S`, `Y₃ = M (S - X₃) - W Y`,
`ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZAIP (S : RcbSlots) (p : Pt) (zzz : Nat) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t5 S.t0 S.t1, .mul S.t2 S.t5 p.y, .mul zzz S.t5 zzz,
    .mul S.t3 p.x S.t1, .mul S.t4 p.x p.x, .add S.t0 S.t4 S.t4, .add S.t4 S.t0 S.t4, .mul S.t0 p.z p.z,
    .mul S.t0 S.a S.t0, .add S.t4 S.t4 S.t0, .mul p.z S.t1 p.z, .mul p.x S.t4 S.t4, .sub p.x p.x S.t3,
    .sub p.x p.x S.t3, .sub S.t3 S.t3 p.x, .mul S.t3 S.t4 S.t3, .sub p.y S.t3 S.t2]

/-- The XYZZ `(p, zzz)` in homogeneous coordinates in place,
`(X ZZZ, Y ZZ, ZZ ZZZ)`. -/
def ztohIP (p : Pt) (zzz : Nat) : List FOp := [.mul p.x p.x zzz, .mul p.y p.y p.z, .mul p.z p.z zzz]

end VG.Impl.Weierstrass
