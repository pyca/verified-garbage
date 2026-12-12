module

import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.P521.Point
public import VerifiedGarbage.Proof.Weierstrass.Order
public import VerifiedGarbage.Proof.Weierstrass.Booth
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
  rw [← beq_iff_eq, ← ladZero_eq]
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

end VG.Proof.P521
