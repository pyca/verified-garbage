module

public import VerifiedGarbage.Impl.Weierstrass.Rcb0

/-!
# The additions of a signed comb

A signed comb adds entries of its tables, affine points, and, between its
rounds, doubles by adding a point to itself. Each is a formula of Renes,
Costello and Batina, by the curve's `a` (`CombForm`): Algorithm 1 for any
curve (`gen`), Algorithms 5 (an affine entry) and 4 for `a = -3` (`m3`), and
Algorithm 8 (an affine entry) and Algorithm 1 for `a = 0` (`m0`, whose
`S.b3` holds `3b` as Algorithm 1's does). Algorithm 1 multiplies 17 times, and
Algorithms 5 and 8 13 times.
-/

-- separate module: `Slots.lean`'s and `Rcb0.lean`'s importers would all be rebuilt for
-- what only the signed combs use.

@[expose] public section

namespace VG.Impl.Weierstrass

/-- The formulas of a comb's additions, by the curve's `a`. -/
inductive CombForm where
  /-- Algorithm 1, with `3b` in the slot `S.b3`. -/
  | gen
  /-- For `a = -3`: Algorithm 5 to add an affine point, else Algorithm 4,
  with `b` in `S.b3`. -/
  | m3
  /-- For `a = 0`: Algorithm 8 to add an affine point, else Algorithm 1,
  with `3b` in `S.b3`. -/
  | m0

namespace CombForm

/-- `o = p + q` by the form, for an affine `q` (`aff`; `q.z` is then not
read, but by `gen`). -/
def ops : CombForm → Bool → RcbSlots → Pt → Pt → Pt → List FOp
  | .gen, _ => rcb
  | .m3, true => rcb3m
  | .m3, false => rcb3
  | .m0, true => rcb0m
  | .m0, false => rcb

/-- What the slot `S.b3` holds, for the curve's `b`. -/
def b3 : CombForm → Nat → Nat
  | .m3, b => b
  | _, b => 3 * b

/-- The form for a curve over `GF(p)` with that `a`. -/
def ofA (p a : Nat) : CombForm := if a = 0 then .m0 else if a + 3 = p then .m3 else .gen

end CombForm

end VG.Impl.Weierstrass
