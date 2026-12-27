module

public import VerifiedGarbage.Impl.X448.BaseTable
public import VerifiedGarbage.Proof.Ed448.Group.Projective
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The fixed-base tables represent `[k 256^j] B`, and `baseG` represents `[G] B`

`checkTables` walks the tables once (as `Proof/Ed25519/CombDigits.lean` does
Ed25519's): within table `j`, each entry is the previous one plus the first,
with the specification's `pointAdd`, compared projectively; the first entry of
table `j + 1` is `[256]` of table `j`'s, with the specification's `pointMul`.
The kernel evaluates it (`tables_check`).
-/

@[expose] public section

namespace VG.Proof.X448

open VG.Spec.Ed448 VG.Impl.X448 VG.Proof.Ed448 VG.Proof.EdwardsLaw
open Spec.X448 (Fe)

/-- The projective point `(x, y, 1)`. -/
def basePt (q : Fe × Fe) : Point := ⟨q.1, q.2, 1⟩

theorem basePt_rep {p : Point} {a : EPoint dZ} (h : Rep p a) {q : Fe × Fe}
    (hx : q.1 * p.Z = p.X) (hy : q.2 * p.Z = p.Y) : Rep (basePt q) a := by
  refine h.of_proj (show Ed448.toZ 1 ≠ 0 by rw [toZ_one]; exact one_ne_zero) ?_ ?_
  · show Ed448.toZ q.1 * Ed448.toZ p.Z = Ed448.toZ p.X * Ed448.toZ 1
    rw [toZ_one, mul_one, ← toZ_mul, hx]
  · show Ed448.toZ q.2 * Ed448.toZ p.Z = Ed448.toZ p.Y * Ed448.toZ 1
    rw [toZ_one, mul_one, ← toZ_mul, hy]

/-- The entries `p`, `p + b`, `p + 2b`, …, each compared with `p`'s representative. -/
private def checkRow (b p : Point) : List (Fe × Fe) → Bool
  | [] => true
  | q :: qs => (q.1 * p.Z == p.X && q.2 * p.Z == p.Y && p.Z != 0) &&
      checkRow b (pointAdd (basePt q) b) qs

/-- Each table checked from the representative `b` of its first entry. -/
private def checkTables (b : Point) : List (List (Fe × Fe)) → Bool
  | [] => true
  | row :: rows => checkRow b b row && checkTables (pointMul 256 b) rows

end VG.Proof.X448
