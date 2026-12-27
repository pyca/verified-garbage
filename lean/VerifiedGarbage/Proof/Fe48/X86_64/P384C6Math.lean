module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainMath
import VerifiedGarbage.Proof.Framework.Omega

/-!
# P-384's six-base comb: the chain's multiples, and why no step is exceptional

Column `j < 64` of the comb is `col e j = Σ_v e v j 2^(64 v)`, with a sign `e v j = ±1` for each base. The chain
starts at `2 P` and takes the columns from the top: after `i` of them it holds `acc e i` times `P`, and the next
column step gives `2 acc e i + col e (63 - i)`. Every step has `R ≠ ±T` and `2 R + T ≠ O`, `T ≠ O` (`step_exc`):
the multiples are below `n`, `acc` is odd (or `2` at the start), and `R ± T` is even and not a multiple of `2^65`,
as the start's `2^(i + 1)` dominates the column's lowest coefficient (`pm_ne`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG.Proof.Fe48.X86_64.P384Chain (not_dvd_odd)

/-- `2^(64 v)` for `v = 1, …, 5`. -/
def V1 : Int := 18446744073709551616
def V2 : Int := 340282366920938463463374607431768211456
def V3 : Int := 6277101735386680763835789423207666416102355444464034512896
def V4 : Int := 115792089237316195423570985008687907853269984665640564039457584007913129639936
def V5 : Int :=
  2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

/-- Signs: `±1` for each base and column. -/
def SgnOk (e : Nat → Nat → Int) : Prop := ∀ v < 6, ∀ j < 64, e v j = 1 ∨ e v j = -1

/-- Column `j`'s multiple. -/
def col (e : Nat → Nat → Int) (j : Nat) : Int :=
  e 0 j + V1 * e 1 j + V2 * e 2 j + V3 * e 3 j + V4 * e 4 j + V5 * e 5 j

/-- The chain's multiple after `i` columns, from `2`. -/
def acc (e : Nat → Nat → Int) : Nat → Int
  | 0 => 2
  | i + 1 => 2 * acc e i + col e (63 - i)

/-- Base `v`'s coefficient in it, without the start. -/
def av (e : Nat → Nat → Int) (v : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => 2 * av e v i + e v (63 - i)

/-- `Σ_v 2^(64 v)` and a bound on the chain's multiples before the last column. -/
def BB : Int := 2135987035920910082510813795406868310032552609100727358564487664277988894699682310826844728852481
def MM : Int :=
  19701003098197239605071526532111351861284462737529289178957870397572497206466361473568138680092635111733965340278783

section
variable {e : Nat → Nat → Int}

theorem acc_eq : ∀ i, acc e i = 2 * 2 ^ i + av e 0 i + V1 * av e 1 i + V2 * av e 2 i + V3 * av e 3 i +
    V4 * av e 4 i + V5 * av e 5 i
  | 0 => by simp [acc, av]
  | i + 1 => by
    rw [acc, acc_eq i, Int.pow_succ]
    simp only [av, col]
    generalize (2 : Int) ^ i = X
    simp only [V1, V2, V3, V4, V5]
    omega

theorem av_bound (he : SgnOk e) {v : Nat} (hv : v < 6) : ∀ i ≤ 64, -(2 ^ i - 1) ≤ av e v i ∧ av e v i ≤ 2 ^ i - 1
  | 0, _ => by simp [av]
  | i + 1, hi => by
    obtain ⟨l, u⟩ := av_bound he hv i (by omega)
    have := he v hv (63 - i) (by omega)
    simp only [av, Int.pow_succ]
    generalize (2 : Int) ^ i = X at *
    omega

theorem av_odd (he : SgnOk e) {v : Nat} (hv : v < 6) : ∀ i, 1 ≤ i → i ≤ 64 → av e v i % 2 = 1
  | 0, h, _ => absurd h (by decide)
  | i + 1, _, hi => by
    have := he v hv (63 - i) (by omega)
    simp only [av]
    omega

theorem pow_le63 {i : Nat} (hi : i ≤ 63) : (1 : Int) ≤ 2 ^ i ∧ (2 : Int) ^ i ≤ 9223372036854775808 := by
  have h1 := Nat.one_le_two_pow (n := i)
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) hi
  rw [show (2 : Int) ^ i = ((2 ^ i : Nat) : Int) by simp]
  rw [show (2 : Nat) ^ 63 = 9223372036854775808 by decide] at h2
  omega

theorem col_bound (he : SgnOk e) {j : Nat} (hj : j < 64) : -BB ≤ col e j ∧ col e j ≤ BB ∧ col e j % 2 = 1 := by
  have h0 := he 0 (by decide) j hj; have h1 := he 1 (by decide) j hj; have h2 := he 2 (by decide) j hj
  have h3 := he 3 (by decide) j hj; have h4 := he 4 (by decide) j hj; have h5 := he 5 (by decide) j hj
  simp only [col, BB, V1, V2, V3, V4, V5]
  omega

/-- Before the last column, the chain's multiple is below `MM`. -/
theorem acc_bound (he : SgnOk e) {i : Nat} (hi : i ≤ 63) : -MM ≤ acc e i ∧ acc e i ≤ MM := by
  rw [acc_eq]
  have b0 := av_bound he (v := 0) (by decide) i (by omega)
  have b1 := av_bound he (v := 1) (by decide) i (by omega)
  have b2 := av_bound he (v := 2) (by decide) i (by omega)
  have b3 := av_bound he (v := 3) (by decide) i (by omega)
  have b4 := av_bound he (v := 4) (by decide) i (by omega)
  have b5 := av_bound he (v := 5) (by decide) i (by omega)
  have hp := pow_le63 hi
  generalize (2 : Int) ^ i = X at *
  simp only [MM, V1, V2, V3, V4, V5] at *
  omega

theorem acc_odd (he : SgnOk e) : ∀ i, 1 ≤ i → i ≤ 64 → acc e i % 2 = 1
  | 0, h, _ => absurd h (by decide)
  | i + 1, _, hi => by
    have := (col_bound he (j := 63 - i) (by omega)).2.2
    simp only [acc]
    omega

private theorem even_pm {a c s : Int} (ha : a % 2 = 1) (hc : c = 1 ∨ c = -1) (hs : s = 1 ∨ s = -1) :
    ∃ r, a + s * c = 2 * r := by
  rcases hs with rfl | rfl
  · exact ⟨(a + c) / 2, by omega_using [ha, hc]⟩
  · exact ⟨(a - c) / 2, by omega_using [ha, hc]⟩

/-- After the start, `R ± T` is not zero modulo `2^65`, and even. -/
theorem pm_ne (he : SgnOk e) {i : Nat} (h1 : 1 ≤ i) (hi : i ≤ 63) (s : Int) (hs : s = 1 ∨ s = -1) :
    acc e i + s * col e (63 - i) ≠ 0 ∧ (acc e i + s * col e (63 - i)) % 2 = 0 := by
  rw [acc_eq]
  have b0 := av_bound he (v := 0) (by decide) i (by omega)
  have o0 := av_odd he (v := 0) (by decide) i h1 (by omega)
  have o1 := av_odd he (v := 1) (by decide) i h1 (by omega)
  have o2 := av_odd he (v := 2) (by decide) i h1 (by omega)
  have o3 := av_odd he (v := 3) (by decide) i h1 (by omega)
  have o4 := av_odd he (v := 4) (by decide) i h1 (by omega)
  have o5 := av_odd he (v := 5) (by decide) i h1 (by omega)
  have g := fun v (hv : v < 6) => he v hv (63 - i) (by omega)
  have hp := pow_le63 hi
  simp only [col]
  generalize (2 : Int) ^ i = X at *
  obtain ⟨r0, h0⟩ := even_pm o0 (g 0 (by decide)) hs
  obtain ⟨r1, h1⟩ := even_pm o1 (g 1 (by decide)) hs
  obtain ⟨r2, h2⟩ := even_pm o2 (g 2 (by decide)) hs
  obtain ⟨r3, h3⟩ := even_pm o3 (g 3 (by decide)) hs
  obtain ⟨r4, h4⟩ := even_pm o4 (g 4 (by decide)) hs
  obtain ⟨r5, h5⟩ := even_pm o5 (g 5 (by decide)) hs
  have hb : 0 < 2 * X + 2 * r0 ∧ 2 * X + 2 * r0 < 2 * 18446744073709551616 := by
    have g0 := g 0 (by decide)
    rcases hs with rfl | rfl <;> omega_using [h0, b0, g0, hp]
  -- All the other columns are multiples of twice `V1`.
  obtain ⟨q, hq⟩ : ∃ q, q = r1 + (18446744073709551616 * r2 + 340282366920938463463374607431768211456 * r3 + 6277101735386680763835789423207666416102355444464034512896 * r4 + 115792089237316195423570985008687907853269984665640564039457584007913129639936 * r5) := ⟨_, rfl⟩
  have e : ∀ A : Int, A = 2 * X + 2 * r0 + 36893488147419103232 * q → A ≠ 0 ∧ A % 2 = 0 := fun A hA => by omega_using [hA, hb]
  refine e _ ?_
  simp only [V1, V2, V3, V4, V5]
  rcases hs with rfl | rfl <;> omega_using [h0, h1, h2, h3, h4, h5, hq]

/-- An even number between `-2n` and `2n`, not zero, is no multiple of an odd `n`. -/
theorem not_dvd_even {n : Nat} (hn : n % 2 = 1) {x : Int} (hx : x % 2 = 0) (h0 : x ≠ 0) (hl : -(2 * (n : Int)) < x)
    (hu : x < 2 * n) : ¬ (n : Int) ∣ x := by
  rintro ⟨k, rfl⟩
  rcases (by omega : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | rfl | rfl | rfl | h
  · have : (n : Int) * (-k - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have e : (n : Int) * (-k - 2) = -(n * k) - 2 * n := by rw [Int.mul_sub, Int.mul_neg]; omega
    omega
  · omega
  · simp at h0
  · omega
  · have : (n : Int) * (k - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have e : (n : Int) * (k - 2) = n * k - 2 * n := by rw [Int.mul_sub]; omega
    omega

/-- Step `i` of the chain has none of the exceptions: with `R = acc e i` and `T = col e (63 - i)`, none of `R`, `T`,
`R - T`, `R + T` and `2 R + T` is a multiple of `n`, if `n` is odd and above `MM + BB`... and the scalar `acc e 64`
is not a multiple of `n`. -/
theorem step_exc (he : SgnOk e) {n : Nat} (hno : n % 2 = 1) (hn : MM + BB < n) (hK : ¬ (n : Int) ∣ acc e 64)
    {i : Nat} (hi : i < 64) :
    ¬ (n : Int) ∣ acc e i ∧ ¬ (n : Int) ∣ col e (63 - i) ∧ ¬ (n : Int) ∣ acc e i - col e (63 - i) ∧
      ¬ (n : Int) ∣ acc e i + col e (63 - i) ∧ ¬ (n : Int) ∣ 2 * acc e i + col e (63 - i) := by
  obtain ⟨cl, cu, co⟩ := col_bound he (j := 63 - i) (by omega)
  obtain ⟨al, au⟩ := acc_bound he (i := i) (by omega)
  have hB : (0 : Int) < BB := by decide
  have hNM : (0 : Int) < MM := by decide
  have hT : ¬ (n : Int) ∣ col e (63 - i) := not_dvd_odd co (by omega) (by omega)
  have h2R : ¬ (n : Int) ∣ 2 * acc e i + col e (63 - i) := by
    rw [show 2 * acc e i + col e (63 - i) = acc e (i + 1) by rw [acc]]
    rcases (by omega : i + 1 = 64 ∨ i + 1 ≤ 63) with h | h
    · rw [h]; exact hK
    · obtain ⟨al', au'⟩ := acc_bound he h
      exact not_dvd_odd (acc_odd he (i + 1) (by omega) (by omega)) (by omega) (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · have a0 : acc e 0 = 2 := rfl
    have hM : (1 : Int) ≤ MM := by decide
    refine ⟨by rw [a0]; exact not_dvd_even hno (by decide) (by decide) (by omega) (by omega), hT,
      not_dvd_odd (by omega) (by omega) (by omega), not_dvd_odd (by omega) (by omega) (by omega), h2R⟩
  · obtain ⟨m0, m2⟩ := pm_ne he h1 (by omega) (-1) (.inr rfl)
    obtain ⟨p0, p2⟩ := pm_ne he h1 (by omega) 1 (.inl rfl)
    rw [show acc e i + -1 * col e (63 - i) = acc e i - col e (63 - i) by omega] at m0 m2
    rw [Int.one_mul] at p0 p2
    exact ⟨not_dvd_odd (acc_odd he i h1 (by omega)) (by omega) (by omega), hT,
      not_dvd_even hno m2 m0 (by omega) (by omega), not_dvd_even hno p2 p0 (by omega) (by omega), h2R⟩

end

end VG.Proof.Fe48.X86_64.P384C6
