module

public import VerifiedGarbage.Impl.Weierstrass.Slots

/-!
# XYZZ coordinates: the mixed addition and the doubling for `a = -3`

`(X, Y, ZZ, ZZZ)` for `(X / ZZ, Y / ZZZ)`, `ZZ³ = ZZZ²`: the formulas as
field programs on slots, which `Proof/Weierstrass/Xyzz.lean` shows keep the
coordinates (`maddZF`, `dblZF`). Moved out of
`Impl/Weierstrass/X86_64/TCombHJ.lean`, in the same namespace.
-/

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `o = p + q` in XYZZ coordinates (`(X, Y, ZZ, ZZZ)` for `(X / ZZ, Y / ZZZ)`,
`ZZ³ = ZZZ²`) for an affine `q` (madd-2008-s: 8 products and 2 squares), with
`p = (X, Y, ZZ)`, `q = (x₂, y₂, ZZZ)` (`p`'s `ZZZ` in `q.z`), the sum's
`(X, Y, ZZ)` in `o` and its `ZZZ` in `S.t5`: `P = x₂ZZ - X`, `R = y₂ZZZ - Y`,
`X₃ = R² - P³ - 2XP²`, `Y₃ = R(XP² - X₃) - YP³`, `ZZ₃ = ZZ P²`,
`ZZZ₃ = ZZZ P³`. It fails for equal points, as `maddJ` does. -/
def maddZ (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.mul S.t0 q.x p.z, .mul S.t1 q.y q.z, .sub S.t0 S.t0 p.x, .sub S.t1 S.t1 p.y, .mul S.t2 S.t0 S.t0,
    .mul S.t3 S.t0 S.t2, .mul S.t4 p.x S.t2, .mul o.z p.z S.t2, .mul S.t5 q.z S.t3, .mul o.x S.t1 S.t1,
    .sub o.x o.x S.t3, .sub o.x o.x S.t4, .sub o.x o.x S.t4, .sub S.t4 S.t4 o.x, .mul S.t4 S.t1 S.t4,
    .mul S.t3 p.y S.t3, .sub o.y S.t4 S.t3]

/-- `o = 2p` in XYZZ coordinates for a curve with `a = -3` (dbl-2008-s-1:
7 products and 2 squares), `p = (X, Y, ZZ)` and its `ZZZ` in `q.z` (`q.x`,
`q.y` not read), the double's `(X, Y, ZZ)` in `o` and its `ZZZ` in `S.t5`:
`U = 2Y`, `V = U²`, `W = UV`, `S = XV`, `M = 3(X - ZZ)(X + ZZ)`,
`X₃ = M² - 2S`, `Y₃ = M(S - X₃) - WY`, `ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZ (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t2 S.t0 S.t1, .mul S.t3 p.x S.t1, .sub S.t4 p.x p.z,
    .add o.x p.x p.z, .mul S.t4 S.t4 o.x, .add o.x S.t4 S.t4, .add S.t4 o.x S.t4, .mul o.z S.t1 p.z,
    .mul S.t5 S.t2 q.z, .mul o.x S.t4 S.t4, .sub o.x o.x S.t3, .sub o.x o.x S.t3, .sub S.t3 S.t3 o.x,
    .mul S.t3 S.t4 S.t3, .mul S.t2 S.t2 p.y, .sub o.y S.t3 S.t2]

end VG.Impl.Weierstrass
