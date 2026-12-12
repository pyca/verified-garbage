module

public import VerifiedGarbage.Impl.Weierstrass.Slots

/-! # The XYZZ doubling for `a = -3`, in place

`Impl/Weierstrass/XyzzIP.lean`'s doubling reads `a`; for a curve with
`a = -3`, dbl-2008-s-1's `M = 3(X - ZZ)(X + ZZ)` saves a product. As a list
of field operations (`FOp`) on any target's slots, an XYZZ point
`(X, Y, ZZ, ZZZ)` in a point's three slots and a fourth, `zzz`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `(p, zzz) = 2 (p, zzz)` in place for an XYZZ point on a curve with
`a = -3`: dbl-2008-s-1 (`dblZF`), `U = 2Y`, `V = U²`, `W = U V`, `S = X V`,
`M = 3(X - ZZ)(X + ZZ)`, `X₃ = M² - 2S`, `Y₃ = M (S - X₃) - W Y`,
`ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZM3IP (S : RcbSlots) (p : Pt) (zzz : Nat) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t2 S.t0 S.t1, .mul S.t3 p.x S.t1, .sub S.t4 p.x p.z,
    .add p.x p.x p.z, .mul S.t4 S.t4 p.x, .add p.x S.t4 S.t4, .add S.t4 p.x S.t4, .mul p.z S.t1 p.z,
    .mul zzz S.t2 zzz, .mul p.x S.t4 S.t4, .sub p.x p.x S.t3, .sub p.x p.x S.t3, .sub S.t3 S.t3 p.x,
    .mul S.t3 S.t4 S.t3, .mul S.t2 S.t2 p.y, .sub p.y S.t3 S.t2]

end VG.Impl.Weierstrass
