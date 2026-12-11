module

public import VerifiedGarbage.Impl.Weierstrass.Rcb0

/-!
# The additions of a signed comb

A signed comb adds entries of its tables, affine points, and, between its
rounds, doubles by adding a point to itself. Each is a formula of Renes,
Costello and Batina, by the curve's `a` (`CombForm`): Algorithm 1 for any
curve (`gen`, with Algorithm 2 for an affine entry), Algorithms 5 (an affine
entry) and 4 for `a = -3` (`m3`), and Algorithm 8 (an affine entry) and
Algorithm 1 for `a = 0` (`m0`, whose `S.b3` holds `3b` as Algorithm 1's
does). Algorithm 1 multiplies 17 times, Algorithm 2 16 times, and
Algorithms 5 and 8 13 times.
-/

-- separate module: `Slots.lean`'s and `Rcb0.lean`'s importers would all be rebuilt for
-- what only the signed combs use.

@[expose] public section

namespace VG.Impl.Weierstrass

/-- `o = p + q` for an affine `q` (`(q.x : q.y : 1)`; `q.z` is not read) on
any curve: Algorithm 2 of Renes, Costello and Batina (the mixed addition: 11
products, 3 by `a` and 2 by `3b`, with `3b` in `S.b3`), which is Algorithm 1
with `Z₂ = 1` (temporaries `t0 … t5`; `o` apart from `p` and `q`). -/
def rcbm (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.mul S.t0 p.x q.x, .mul S.t1 p.y q.y, .add S.t3 q.x q.y, .add S.t4 p.x p.y,
    .mul S.t3 S.t3 S.t4, .add S.t4 S.t0 S.t1, .sub S.t3 S.t3 S.t4, .mul S.t4 q.x p.z,
    .add S.t4 S.t4 p.x, .mul S.t5 q.y p.z, .add S.t5 S.t5 p.y, .mul o.z S.a S.t4,
    .mul o.x S.b3 p.z, .add o.z o.x o.z, .sub o.x S.t1 o.z, .add o.z S.t1 o.z,
    .mul o.y o.x o.z, .add S.t1 S.t0 S.t0, .add S.t1 S.t1 S.t0, .mul S.t2 S.a p.z,
    .mul S.t4 S.b3 S.t4, .add S.t1 S.t1 S.t2, .sub S.t2 S.t0 S.t2, .mul S.t2 S.a S.t2,
    .add S.t4 S.t4 S.t2, .mul S.t0 S.t1 S.t4, .add o.y o.y S.t0, .mul S.t0 S.t5 S.t4,
    .mul o.x S.t3 o.x, .sub o.x o.x S.t0, .mul S.t0 S.t3 S.t1, .mul o.z S.t5 o.z,
    .add o.z o.z S.t0]

/-- The formulas of a comb's additions, by the curve's `a`. -/
inductive CombForm where
  /-- Algorithm 2 to add an affine point, else Algorithm 1, with `3b` in the
  slot `S.b3`. -/
  | gen
  /-- For `a = -3`: Algorithm 5 to add an affine point, else Algorithm 4,
  with `b` in `S.b3`. -/
  | m3
  /-- For `a = 0`: Algorithm 8 to add an affine point, else Algorithm 1,
  with `3b` in `S.b3`. -/
  | m0

namespace CombForm

/-- `o = p + q` by the form, for an affine `q` (`aff`; `q.z` is then not
read). -/
def ops : CombForm → Bool → RcbSlots → Pt → Pt → Pt → List FOp
  | .gen, true => rcbm
  | .gen, false => rcb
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
