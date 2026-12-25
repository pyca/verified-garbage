module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The P-384 AVX2 inversion on x86-64: the end, as integers

The end of the inversion (`Impl.Weierstrass.X86_64.Inv30.finish`): `d`,
negated if `f = -1`, plus `32 m`, is reduced by `2^64` and then by `2^11`
(`redc`: `w + q m` for `q = w (-1/m) mod 2^k` is divisible by `2^k`, and its
quotient is `w 2^-k` modulo `m`, below `w / 2^k + m`), and the result less `m`
if it is at least `m`. For `|d| < 19 m` the value is positive and below
`51 m`, so after the reductions it is below `2 m`, and the end leaves the
residue of `±d 2^-75` in `[0, m)` (`finish_val`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

/-- One Montgomery reduction by `2^k`: `q = w mi mod 2^k`, for `mi m = -1 mod 2^k`. -/
def redcQ (k : Nat) (mi w : Int) : Int := w * mi % 2 ^ k

theorem redc_dvd {k : Nat} {m mi w : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ k]) :
    (w + redcQ k mi w * m) % 2 ^ k = 0 := by
  have h : w + redcQ k mi w * m ≡ w + w * mi * m [ZMOD 2 ^ k] :=
    ((Int.mod_modEq (w * mi) _).mul_right m).add_left w
  rw [mul_assoc] at h
  have h2 : w + w * (mi * m) ≡ w + w * -1 [ZMOD 2 ^ k] := (hmi.mul_left w).add_left w
  have := h.trans h2
  rw [show w + w * -1 = 0 by ring] at this
  exact this

/-- The quotient is `w 2^-k` modulo `m`: `r 2^k = w + q m`. -/
theorem redc_mul {k : Nat} {m mi w : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ k]) :
    (w + redcQ k mi w * m) / 2 ^ k * 2 ^ k = w + redcQ k mi w * m :=
  Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (redc_dvd hmi))

/-- And it is below `w / 2^k + m`, for `0 ≤ w` and `0 < m`. -/
theorem redc_lt {k : Nat} {m mi w : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ k]) (hm : 0 < m) (hw : 0 ≤ w) :
    0 ≤ (w + redcQ k mi w * m) / 2 ^ k ∧ (w + redcQ k mi w * m) / 2 ^ k * 2 ^ k < w + 2 ^ k * m := by
  have hq0 : 0 ≤ redcQ k mi w := Int.emod_nonneg _ (by positivity)
  have hq1 : redcQ k mi w < 2 ^ k := Int.emod_lt_of_pos _ (by positivity)
  rw [redc_mul hmi]
  refine ⟨Int.ediv_nonneg (by nlinarith) (by positivity), ?_⟩
  nlinarith

/-- The end's value: for `|d| < 19 m`, `v = d + 32 m` is positive and below `51 m`; its reductions by `2^64`
and `2^11` are below `2 m`, and their product by `2^75` is `v` modulo `m`. -/
theorem finish_val {m mi d v r₁ r₂ : Int} (hmi : mi * m ≡ -1 [ZMOD 2 ^ 64]) (hm : 0 < m)
    (hd : -(19 * m) < d ∧ d < 19 * m) (hv : v = d + 32 * m)
    (h₁ : r₁ = (v + redcQ 64 mi v * m) / 2 ^ 64) (h₂ : r₂ = (r₁ + redcQ 11 mi r₁ * m) / 2 ^ 11) :
    0 ≤ r₂ ∧ r₂ < 2 * m ∧ r₂ * 2 ^ 75 ≡ v [ZMOD m] := by
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have hv2 : v < 51 * m := by rw [hv]; linarith
  have hmi11 : mi * m ≡ -1 [ZMOD 2 ^ 11] :=
    hmi.of_dvd (show (2 : Int) ^ 11 ∣ 2 ^ 64 from pow_dvd_pow 2 (by norm_num))
  obtain ⟨h1a, h1b⟩ := redc_lt hmi hm hv0
  rw [← h₁] at h1a h1b
  obtain ⟨h2a, h2b⟩ := redc_lt hmi11 hm h1a
  rw [← h₂] at h2a h2b
  have r1lt : r₁ < 2 * m := by nlinarith
  refine ⟨h2a, by nlinarith, ?_⟩
  have e1 := redc_mul (w := v) hmi
  have e2 := redc_mul (w := r₁) hmi11
  rw [← h₁] at e1
  rw [← h₂] at e2
  have : r₂ * 2 ^ 75 = v + (redcQ 64 mi v + redcQ 11 mi r₁ * 2 ^ 64) * m := by
    have : r₂ * 2 ^ 75 = (r₂ * 2 ^ 11) * 2 ^ 64 := by ring
    rw [this, e2, add_mul, e1]; ring
  rw [this]
  exact (Int.modEq_iff_dvd.mpr ⟨redcQ 64 mi v + redcQ 11 mi r₁ * 2 ^ 64, by ring⟩).symm

end VG.Proof.Weierstrass.X86_64.Inv30
