module

public import VerifiedGarbage.Proof.Ed448.SignedComb
import VerifiedGarbage.Proof.Ed448.Group.Projective
import VerifiedGarbage.Proof.Ed448.Group.Decode
import VerifiedGarbage.Proof.X448.BaseDigits
public import VerifiedGarbage.Proof.X448.BaseAdd
public import VerifiedGarbage.Proof.X448.BaseTable
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring

/-!
# edwards448: the comb's addition is the group law's

Untrusted and target-independent.
-/

@[expose] public section

namespace VG.Proof.Ed448

set_option exponentiation.threshold 1024

open Spec.Ed448 (Point)
open EdwardsLaw
open VG.Proof.X448

theorem affAdd_eq (p : Point) (q : Spec.X448.Fe × Spec.X448.Fe) :
    affAdd p q = addPt p (basePt q) := by
  simp only [affAdd, addPt, basePt, Point.mk.injEq]
  refine ⟨Ed448.toZ_inj.1 ?_, Ed448.toZ_inj.1 ?_, Ed448.toZ_inj.1 ?_⟩ <;>
    simp only [toZ_add, toZ_sub, toZ_mul, toZ_zero, toZ_one] <;> ring

end VG.Proof.Ed448
