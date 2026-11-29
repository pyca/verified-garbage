module

public import VerifiedGarbage.Proof.Weierstrass.Complete
public import VerifiedGarbage.Spec.BrainpoolP224r1
import VerifiedGarbage.Proof.BrainpoolP224r1.Prime
import VerifiedGarbage.Proof.Weierstrass.Group
import VerifiedGarbage.Proof.Weierstrass.Cubic

/-!
# brainpoolP224r1 is a curve the proofs apply to

`p` is prime (`Prime.lean`), and `x³ + a x + b` has no root modulo `p`, so the
curve has no point of order 2 (a certificate for `noTwoTorsion_of_cert`:
`g = x^p` and the inverse `v` of `g - x` modulo `x³ + a x + b`, found by
computer algebra and checked by the kernel). So its group law is the one the
proofs of the code take (`law`), which only the modules
`Proof/BrainpoolP224r1/<Target>/Law.lean` import, privately (the registration files import those).
-/

@[expose] public section

namespace VG.Proof.BrainpoolP224r1

open Spec.Weierstrass Weierstrass

/-- The curve's field, as a literal: the elaborator would compute with `p`
(above its threshold) to compare the curve's `p` with `Spec.BrainpoolP224r1.p`, or to
reduce `ZMod p`. -/
theorem curve_p : Spec.BrainpoolP224r1.curve.p = 22721622932454352787552537995910928073340732145944992304435472941311 := by
  decide +kernel

theorem curve_p_prime : Nat.Prime Spec.BrainpoolP224r1.curve.p := by
  rw [curve_p]
  exact Nat.prime_def.mpr prime_22721622932454352787552537995910928073340732145944992304435472941311

/-- `-a` modulo `p`. -/
private def negA : Nat :=
  11700897659828610425606057162896584057997275227276536242846471430588

/-- `-b` modulo `p`. -/
private def negB : Nat :=
  18772016306400978756764611538215788307222289199892680892921943982324

/-- `x^p` modulo `x³ + a x + b`. -/
private def xPow : Tri :=
  (928194210655188825773569521006013736706822165389335341286690966324,
    15163234603107232393335921061319581826599488492853347785759225855144,
    17124026111613505458401006324393123359350541924811786870076305102141)

/-- The inverse of `x^p - x` modulo `x³ + a x + b`. -/
private def xPowInv : Tri :=
  (21213892938015945545597082772589297824092146818263170675852146397638,
    2334923022141376185092217891892732897499336396810527250141559708482,
    6959669552391944620225386365448164800752207546902971350913933966495)

private theorem xPow_eq : powT Spec.BrainpoolP224r1.curve.p negA negB 224 (0, 1, 0) Spec.BrainpoolP224r1.curve.p = xPow := by
  decide +kernel

private theorem xPowInv_mul : mulT Spec.BrainpoolP224r1.curve.p negA negB xPowInv
    (xPow.1, (xPow.2.1 + Spec.BrainpoolP224r1.curve.p - 1) % Spec.BrainpoolP224r1.curve.p, xPow.2.2) = (1, 0, 0) := by
  decide +kernel

/-- The curve is `Good`: `x³ + a x + b` has no root modulo `p`, by the
certificate (`Good.of_cert`, which states nothing in `ZMod p` here). -/
theorem good : Good Spec.BrainpoolP224r1.curve :=
  Good.of_cert Spec.BrainpoolP224r1.curve curve_p_prime (by rw [curve_p]; decide) negA negB 224 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) xPow xPowInv xPow_eq xPowInv_mul

theorem law : Law Spec.BrainpoolP224r1.curve := good.law

end VG.Proof.BrainpoolP224r1
