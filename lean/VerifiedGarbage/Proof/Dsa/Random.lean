module

public import VerifiedGarbage.Spec.Dsa.Random
import VerifiedGarbage.Proof.Framework.Omega

/-! # Scalar-sampling invariants shared by randomized signing and key generation

These establish the bounds needed by the byte-tape implementation without
assuming primality, supported domain sizes, or uniformly distributed inputs.
-/

@[expose] public section

namespace VG.Proof.Dsa.Random
open VG.Spec.Dsa.Random

/-- Every successful sample is a nonzero scalar strictly below q. -/
theorem sample_range (q fuel : Nat) (rand : List VG.Byte) (k : Nat)
    (hk : (sample q fuel rand).scalar = some k) : 0 < k ∧ k < q := by
  induction fuel generalizing rand with
  | zero => simp [sample] at hk
  | succ fuel ih =>
    simp only [sample] at hk
    split at hk
    · simp at hk
    · split at hk
      · simp at hk
      · split at hk
        next h =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          cases hk
          exact h
        next _ => exact ih _ hk

/-- The sampler never consumes a partial draw or reads beyond its tape. -/
theorem sample_used_le (q fuel : Nat) (rand : List VG.Byte) :
    (sample q fuel rand).used ≤ rand.length := by
  induction fuel generalizing rand with
  | zero => simp [sample]
  | succ fuel ih =>
    simp only [sample]
    split
    · simp
    · split
      · simp
      next h =>
        split
        · simp only
          omega_using [h]
        · have hi := ih (rand.drop (drawBytes q))
          simp only [List.length_drop] at hi
          simp only
          omega_using [h, hi]

end VG.Proof.Dsa.Random
