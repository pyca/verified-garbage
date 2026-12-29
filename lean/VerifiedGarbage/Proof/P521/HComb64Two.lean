module

public import VerifiedGarbage.Proof.Weierstrass.HambFour
public import VerifiedGarbage.Proof.P521.HComb64Safe
import VerifiedGarbage.Proof.Framework.Omega

/-! # p521: the signed comb in 4 rounds with two sums

Two sums, `A₀` of rounds `2` and `0` and `A₁` of rounds `3` and `1`, each from
comb `0` up (`Proof/Weierstrass/HambFour.lean`'s order, whose bounds need
`2^N < 2 n`): neither sum's additions fail for any scalar, before the
quadrupling (`hcomb64Up1`) or after it (`hcomb64Up2`), by the kernel's check of
the multiples of `n` in reach (`decCheck`). The sums are those of the comb in
2 rounds (`hHalf_two`), so that `hcomb6Diff` is about their last addition too.
-/

-- separate module: the kernel's checks of the comb's sums, the curve's and not the target's, which no change
-- to a proof that uses them should repeat.

@[expose] public section

namespace VG.Proof.P521

open VG.Proof.Weierstrass

private theorem chkLo : decCheck (fun q => if q % 2 = 0 then [1, -1] else [0]) 264 Spec.P521.curve.n 42 (fun _ => false) = true := by
  decide +kernel

private theorem chkUp : decCheck (fun q => if q % 2 = 0 then [0, 1, -1] else [1, -1]) 264 Spec.P521.curve.n 42 (fun _ => false) = true := by
  decide +kernel

private theorem len1 : (1 : Int) * (2 ^ (264 * 2) - 1) < 3 * ((42 + 1) * Spec.P521.curve.n) := by decide +kernel

private theorem n126 : 2 ^ (126 * 4) < 2 * Spec.P521.curve.n := by decide +kernel

/-- No sum of signs at the lowest `6 c` teeth is a multiple of `n`. -/
theorem ndvdLo64 {c : Nat} (hc1 : 1 ≤ c) (hc : c ≤ 22) {x : Nat → Int}
    (hx : ∀ q, if q < c * 6 then x q = 1 ∨ x q = -1 else x q = 0) : ¬ (Spec.P521.curve.n : Int) ∣ psum 4 x 132 := by
  have hb : ∀ q, -1 ≤ x q ∧ x q ≤ 1 := fun q => by
    have := hx q; split at this <;> omega
  by_cases h22 : c = 22
  · subst h22
    rw [psum_congr (g := fun q => x q + 4 * (fun _ => 0) q) fun q _ => by simp, psum4_qsum, qsum_dsum]
    refine ndvd_of_decCheck chkLo (fun q hq => ?_) (c := 1) (fun q _ => ?_) len1
    · by_cases h : q % 2 = 0
      · rw [ite_eq_left h, ite_eq_left h]
        have := hx (q / 2)
        rw [ite_eq_left (by omega)] at this
        rcases this with h | h <;> rw [h] <;> decide
      · rw [ite_eq_right h, ite_eq_right h]; decide
    · split
      · exact hb _
      · decide
  · rw [psum_ext (a := 126) (by decide) fun q hq => by have := hx q; rwa [ite_eq_right (by omega)] at this]
    refine psum_ndvd_top (by decide) hb (a := 0) (fun q hq => absurd hq (Nat.not_lt_zero q)) ?_ (by decide) n126
    have := hx 0
    rwa [ite_eq_left (by omega)] at this

/-- Nor is four times a sum of signs at every tooth, and any of `0` and signs. -/
theorem ndvdUp64 {e x : Nat → Int} (he : ∀ q, e q = 1 ∨ e q = -1) (hx : ∀ q, -1 ≤ x q ∧ x q ≤ 1) :
    ¬ (Spec.P521.curve.n : Int) ∣ psum 4 (fun q => 4 * e q + x q) 132 := by
  rw [psum_congr (g := fun q => x q + 4 * e q) fun q _ => Int.add_comm _ _, psum4_qsum, qsum_dsum]
  refine ndvd_of_decCheck chkUp (fun q _ => ?_) (c := 1) (fun q _ => ?_) len1
  · by_cases h : q % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h]
      have := hx (q / 2)
      rcases (by omega : x (q / 2) = 0 ∨ x (q / 2) = 1 ∨ x (q / 2) = -1) with h | h | h <;> rw [h] <;> decide
    · rw [ite_eq_right h, ite_eq_right h]
      rcases he (q / 2) with h | h <;> rw [h] <;> decide
  · split
    · exact hx _
    · have := he (q / 2); omega

/-- Before the quadrupling: before comb `j` (`1 ≤ j ≤ 22`) of round `i`, the sum of combs `0` to `j - 1` is no multiple
of `n`, nor (`j < 22`) is it less comb `j`'s digit. -/
theorem hcomb64Up1 (B i : Nat) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 22) :
    ¬ (Spec.P521.curve.n : Int) ∣ hLoS B 6 4 i j ∧
      (j < 22 → ¬ (Spec.P521.curve.n : Int) ∣ (hLoS B 6 4 i j - hDig B 6 4 j i)) := by
  refine ⟨?_, fun hjn => ?_⟩
  · rw [hLoS_psum B 6 4 i (M := 132) j (by omega)]
    refine ndvdLo64 hj1 hj fun q => ?_
    split
    · exact hEps_pm _ _
    · rfl
  · rw [hLoS_psum B 6 4 i (M := 132) j (by omega), hDig_rsumN B 6 4 j i (M := 132) (by omega), Int.sub_eq_add_neg, ← psum_neg,
      ← psum_add]
    refine ndvdLo64 (c := j + 1) (by omega) hjn fun q => ?_
    by_cases h1 : q < j * 6
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega), Int.neg_zero, Int.add_zero]; exact hEps_pm _ _
    · by_cases h2 : q < j * 6 + 6
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left (by omega), Int.zero_add]
        rcases hEps_pm B (q * 4 + i) with h | h <;> rw [h] <;> decide
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by omega)]; rfl

/-- After it: before comb `j` (`j ≤ 22`) of round `i₀`, four times round `i₁`'s digits and the sum of combs `0` to
`j - 1` of round `i₀` is no multiple of `n`, nor (`j < 22`) is it less comb `j`'s digit. -/
theorem hcomb64Up2 (B i₁ i₀ : Nat) {j : Nat} (hj : j ≤ 22) :
    ¬ (Spec.P521.curve.n : Int) ∣ (4 * hRound B 6 4 22 i₁ + hLoS B 6 4 i₀ j) ∧
      (j < 22 → ¬ (Spec.P521.curve.n : Int) ∣ (4 * hRound B 6 4 22 i₁ + hLoS B 6 4 i₀ j - hDig B 6 4 j i₀)) := by
  rw [hRound_rsum, hLoS_psum B 6 4 i₀ (M := 22 * 6) j (by omega), ← psum_mul, ← psum_add]
  refine ⟨ndvdUp64 (fun q => hEps_pm _ _) fun q => ?_, fun hjn => ?_⟩
  · split
    · rcases hEps_pm B (q * 4 + i₀) with h | h <;> rw [h] <;> decide
    · decide
  · rw [hDig_rsumN B 6 4 j i₀ (M := 22 * 6) (by omega), Int.sub_eq_add_neg, ← psum_neg, ← psum_add,
      psum_congr fun q _ => Int.add_assoc _ _ _]
    refine ndvdUp64 (fun q => hEps_pm _ _) fun q => ?_
    have h := hEps_pm B (q * 4 + i₀)
    split <;> split <;> omega

/-- The sums are those of the comb in 2 rounds. -/
theorem hHalf_two (B : Nat) {h : Nat} (hh : h < 2) : hHalf B 6 22 h = hLo B 6 h 44 := by
  unfold hHalf
  rw [hLo_round, hRound_rsum, hRound_rsum, hRound_qsum, ← psum_mul, ← psum_add]
  rw [psum_congr (g := fun q => (fun q => hEps B (q * 4 + h)) q + 4 * (fun q => hEps B (q * 4 + (2 + h))) q) fun q _ => Int.add_comm _ _,
    psum4_qsum]
  refine qsum_congr fun q _ => ?_
  split
  · congr 1; omega
  · congr 1; omega

end VG.Proof.P521
