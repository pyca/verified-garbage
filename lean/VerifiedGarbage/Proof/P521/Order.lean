module

import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.P521.Point
public import VerifiedGarbage.Proof.Weierstrass.Order
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.BoothSpaced
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Spec.P521
public import Aesop.BuiltinRules

/-!
# P-521: `G` has order `n`, for the comb with Booth's digits

The kernel evaluates the ladder for `n` (`ladRep_n`), whose `Z` is zero, so
`[n]G = O` (`mul_n_of`); `n` is prime (`Prime.lean`), so the multiples of `G`
below `n` are coprime to it (`n_cop`).
-/

@[expose] public section

namespace VG.Proof.P521

open Spec.Weierstrass Weierstrass

theorem ladRep_n : (ladRep Spec.P521.curve (Fin.ofNat _ Spec.P521.curve.gx)
    (Fin.ofNat _ Spec.P521.curve.gy) 1 Spec.P521.curve.n 521 521).2.2 = 0 := by
  decide +kernel

theorem mul_n_of (hC : Law Spec.P521.curve) : mul Spec.P521.curve.n (G Spec.P521.curve) = .infinity :=
  mul_n_of_ladRep hC onCurve_G (by decide +kernel) ladRep_n

theorem n_cop : ∀ m, 0 < m → m < Spec.P521.curve.n → Nat.gcd m Spec.P521.curve.n = 1 := by
  intro m h0 h1
  rcases n_prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right m Spec.P521.n) with h | h
  · exact h
  · have : Spec.P521.n ∣ m := h ▸ Nat.gcd_dvd_left m Spec.P521.n
    exact absurd (Nat.le_of_dvd h0 this) (by show ¬ (Spec.P521.n ≤ m); exact Nat.not_le.mpr h1)

/-- What the comb with Booth's digits needs of P-521, for its `75` digits of
`7` bits and scalars below `2⁵²¹` (with the exponent as callers state it, so
that no one evaluates the power). -/
theorem booth (hC : Law Spec.P521.curve) {J k : Nat} (hJ : J = 75) (hk : k = 521) :
    BoothOk Spec.P521.curve 7 J (2 ^ k) := by
  subst hJ hk
  exact ⟨mul_n_of hC, by decide, n_cop, by decide +kernel, by decide, by decide +kernel⟩

/-- The arithmetic of `sne_half`: `n` does not divide `P - e` for the sum `P`
below iteration `1 ≤ j ≤ 37` of a comb of every other window of `7` bits
and its term `e = d 2^(14 j)`, `d ≠ 0`. Their difference is below `32 n`;
it is not zero (`|P| < 2^(14 j) ≤ |e|`), and modulo `2^14` it is the
lowest digit `d₀`, `|d₀| ≤ 64`, which no multiple of `n` below `32 n` is. -/
theorem half_not_dvd {wo k j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 37) (hm : bmag 7 k (2 * j + wo) ≠ 0) :
    ¬ (Spec.P521.curve.n : Int) ∣ spart 7 2 wo k j - bdig 7 k (2 * j + wo) * ((2 ^ (7 * 2 * j) : Nat) : Int) := by
  rintro ⟨x, hx⟩
  have hP := spart_abs_le (w := 7) (by decide) 2 wo k j
  obtain ⟨a, ha⟩ := spart_dvd 7 2 wo k j hj
  have hd0 := bmag_le (w := 7) (by decide) k wo
  have hd := bmag_le (w := 7) (by decide) k (2 * j + wo)
  have hnq : Spec.P521.curve.n = 16384 * (Spec.P521.curve.n / 16384) + 9225 := by decide +kernel

  have hE : 2 ^ (7 * 2 * j) = 16384 * 2 ^ (14 * (j - 1)) := by
    rw [show 7 * 2 * j = 14 + 14 * (j - 1) by omega_using [hj], Nat.pow_add]
  obtain ⟨B, hE', hnb⟩ : ∃ B, 2 ^ (14 * (j - 1)) ≤ B ∧ 65536 * B < Spec.P521.curve.n :=
    ⟨2 ^ (14 * 36), Nat.pow_le_pow_right Nat.zero_lt_two (by omega_using [hj']), by decide +kernel⟩
  have h14 : (2 : Nat) ^ (7 * 2) - 1 = 16383 := by decide
  have h6 : (2 : Nat) ^ (7 - 1) = 64 := by decide
  rw [h14, h6] at hP
  rw [h6] at hd0 hd
  have hb0 : bdig 7 k wo = bmag 7 k wo ∨ bdig 7 k wo = -(bmag 7 k wo : Int) := by unfold bmag; omega_using []
  have hb : bdig 7 k (2 * j + wo) = bmag 7 k (2 * j + wo) ∨
      bdig 7 k (2 * j + wo) = -(bmag 7 k (2 * j + wo) : Int) := by unfold bmag; omega_using []
  rw [hE] at hP hx
  rw [show (7 * 2 : Nat) = 14 from rfl, show (2 ^ 14 : Nat) = 16384 from rfl] at ha
  rw [hnq] at hx hnb
  generalize Spec.P521.curve.n / 16384 = q at hx hnb
  have hF := Nat.one_le_two_pow (n := 14 * (j - 1))
  generalize 2 ^ (14 * (j - 1)) = F at hP hx hE' hF
  generalize spart 7 2 wo k j = P at hP hx ha
  generalize bdig 7 k wo = d0 at ha hb0
  generalize bdig 7 k (2 * j + wo) = d at hx hb
  generalize bmag 7 k wo = m0 at hb0 hd0
  generalize bmag 7 k (2 * j + wo) = m at hb hd hm
  -- `|x| < 32`.
  have hx32 : x.natAbs < 32 := by
    refine Classical.byContradiction fun h => ?_
    have h1 : 32 * (16384 * q + 9225) ≤ (16384 * q + 9225) * x.natAbs := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega_using [h])
    have h2 : (((16384 * q + 9225 : Nat) : Int) * x).natAbs = (16384 * q + 9225) * x.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [← hx] at h2
    have h3 : (d * ((16384 * F : Nat) : Int)).natAbs = m * (16384 * F) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      rcases hb with rfl | rfl
      · rw [Int.natAbs_natCast]
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
    have h4 := Int.natAbs_sub_le P (d * ((16384 * F : Nat) : Int))
    have h5 : m * (16384 * F) ≤ 64 * (16384 * F) := Nat.mul_le_mul_right _ hd
    generalize (((16384 * q + 9225 : Nat) : Int) * x).natAbs = Y at h2
    generalize (P - d * ((16384 * F : Nat) : Int)).natAbs = Z at h2 h4
    generalize m * (16384 * F) = MF at h3 h5
    generalize (d * ((16384 * F : Nat) : Int)).natAbs = DF at h3 h4
    generalize (16384 * q + 9225) * x.natAbs = W at h1 h2
    omega_using [hP, hE', hnb, h1, h2, h3, h4, h5]
  -- Modulo `2^14`.
  by_cases hx0 : x = 0
  · -- `P = e`: `|P| < 2^(14 j) ≤ |e|`.
    subst hx0
    rw [Int.mul_zero] at hx
    have h3 : (d * ((16384 * F : Nat) : Int)).natAbs = m * (16384 * F) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      rcases hb with rfl | rfl
      · rw [Int.natAbs_natCast]
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
    have h5 : 16384 * F ≤ m * (16384 * F) := Nat.le_mul_of_pos_left _ (by omega_using [hm])
    have hPe : P = d * ((16384 * F : Nat) : Int) := Int.sub_eq_zero.mp hx
    rw [← hPe] at h3
    generalize m * (16384 * F) = MF at h3 h5
    omega_using [hP, h3, h5, hF]
  · have hq' : ((16384 * q + 9225 : Nat) : Int) = 16384 * (q : Int) + 9225 := by omega_using []
    have hF' : ((16384 * F : Nat) : Int) = 16384 * (F : Int) := by omega_using []
    have hxq : ((16384 * q + 9225 : Nat) : Int) * x = 16384 * ((q : Int) * x) + 9225 * x := by
      rw [hq', Int.add_mul, Int.mul_assoc]
    have hdF : d * ((16384 * F : Nat) : Int) = 16384 * (d * F) := by rw [hF', Int.mul_left_comm]
    rw [hxq, hdF] at hx
    generalize (q : Int) * x = Z at hx
    generalize d * (F : Int) = DF at hx
    have key : (9225 * x - d0) % 16384 = 0 := by omega_using [hx, ha]
    have hc : ∀ y : Nat, y < 63 → y ≠ 31 → 64 < (((y : Int) - 31) * 9225) % 16384 ∧ (((y : Int) - 31) * 9225) % 16384 < 16320 := by
      decide
    have := hc (x + 31).toNat (by omega_using [hx32]) (by omega_using [hx0])
    rw [Int.toNat_of_nonneg (by omega_using [hx32]), Int.add_sub_cancel] at this
    have e1 := Int.emod_add_mul_ediv (9225 * x - d0) 16384
    have e2 := Int.emod_add_mul_ediv (x * 9225) 16384
    rw [key] at e1
    generalize (9225 * x - d0) / 16384 = a1 at e1
    generalize (x * 9225) / 16384 = a2 at e2
    generalize (x * 9225) % 16384 = r at e2 this
    have ht : r - d0 = 16384 * (a1 - a2) := by omega_using [e1, e2]
    generalize a1 - a2 = t at ht
    have h1 : 0 < r - d0 := by omega_using [this, hb0, hd0]
    have h2 : r - d0 < 16384 := by omega_using [this, hb0, hd0]
    rw [ht] at h1 h2
    omega_using [h1, h2]

/-- The two combs of every other window of `7` bits, of `38` tables and `37`,
never meet equal points. -/
theorem halfOk (hC : Law Spec.P521.curve) {J k : Nat} (hJ : J = 38) (hk : k = 521) :
    HalfOk Spec.P521.curve 7 J (2 ^ k) := by
  subst hJ hk
  intro k _
  refine ⟨fun j hj hjJ hm h => half_not_dvd hj (by omega_using [hjJ]) hm ?_,
    fun j hj hjJ hm h => half_not_dvd hj (by omega_using [hjJ]) hm ?_⟩ <;>
  · rw [show 2 * 7 * j = 7 * 2 * j by omega_using []] at *
    exact hC.zmul_dvd onCurve_G (mul_n_of hC) (by decide) n_cop h

end VG.Proof.P521
