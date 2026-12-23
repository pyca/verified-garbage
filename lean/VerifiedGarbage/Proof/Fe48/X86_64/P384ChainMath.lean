module

public import VerifiedGarbage.Proof.Weierstrass.Tangent
public import VerifiedGarbage.Proof.Weierstrass.WinJacMath
public import VerifiedGarbage.Proof.Weierstrass.HambSafe

/-!
# P-384's run-time comb: the columns' multiples

Column `c < 24` of the comb is the sum of four table entries, one a part: `d c j · 2^(96 j) P` with an odd digit
`|d c j| ≤ 15` (`colv`). The chain takes the columns from the top: after `t` of them it holds `acc t` times `P`, and
the next window gives `16 acc t + colv (23 - t)` (`acc`). Every addition but the last has distinct abscissas
(`win_exc`): the multiples are odd or sixteen times odd, and below `n` (`acc_bound`). The group's sums likewise
(`grp_exc`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Chain

open Spec.Weierstrass VG.Proof.Weierstrass

/-- `2^96`, `2^192` and `2^288`. -/
def W1 : Int := 79228162514264337593543950336
def W2 : Int := 6277101735386680763835789423207666416102355444464034512896
def W3 : Int := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056

theorem w1_eq : W1 = 2 ^ 96 := by decide
theorem w2_eq : W2 = 2 ^ 192 := by decide
theorem w3_eq : W3 = 2 ^ 96 * 2 ^ 192 := by decide

/-- Column `c`'s multiple. -/
def colv (d : Nat → Nat → Int) (c : Nat) : Int := d c 0 + W1 * d c 1 + W2 * d c 2 + W3 * d c 3

/-- The top `t` columns' multiple. -/
def acc (d : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => 16 * acc d t + colv d (23 - t)

/-- Odd digits of at most 15. -/
def DigOk (d : Nat → Nat → Int) : Prop := ∀ c < 24, ∀ j < 4, d c j % 2 = 1 ∧ -15 ≤ d c j ∧ d c j ≤ 15

/-- `Σ_j 2^(96 j)`. -/
def GG : Int := 1 + W1 + W2 + W3

/-- A bound below `2^381`. -/
def N381 : Nat :=
  4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788352

section
variable {d : Nat → Nat → Int}

theorem colv_bound (hd : DigOk d) {c : Nat} (hc : c < 24) : -(15 * GG) ≤ colv d c ∧ colv d c ≤ 15 * GG := by
  obtain ⟨_, a0, b0⟩ := hd c hc 0 (by decide)
  obtain ⟨_, a1, b1⟩ := hd c hc 1 (by decide)
  obtain ⟨_, a2, b2⟩ := hd c hc 2 (by decide)
  obtain ⟨_, a3, b3⟩ := hd c hc 3 (by decide)
  simp only [colv, GG, W1, W2, W3]
  omega

theorem colv_odd (hd : DigOk d) {c : Nat} (hc : c < 24) : colv d c % 2 = 1 := by
  obtain ⟨o0, _⟩ := hd c hc 0 (by decide)
  simp only [colv, W1, W2, W3]
  omega

theorem acc_bound (hd : DigOk d) : ∀ t ≤ 24, -(GG * (16 ^ t - 1)) ≤ acc d t ∧ acc d t ≤ GG * (16 ^ t - 1)
  | 0, _ => by simp [acc]
  | t + 1, ht => by
    obtain ⟨l, u⟩ := acc_bound hd t (by omega)
    obtain ⟨cl, cu⟩ := colv_bound hd (c := 23 - t) (by omega)
    simp only [acc, Int.pow_succ]
    generalize (16 : Int) ^ t = X at *
    simp only [GG, W1, W2, W3] at *
    omega

theorem acc_odd (hd : DigOk d) : ∀ t, 1 ≤ t → t ≤ 24 → acc d t % 2 = 1
  | 0, h, _ => absurd h (by decide)
  | t + 1, _, ht => by
    have := colv_odd hd (c := 23 - t) (by omega)
    simp only [acc]
    omega

/-- An odd number between `-n` and `n` is no multiple of `n`. -/
theorem not_dvd_odd {n : Nat} {x : Int} (hx : x % 2 = 1) (hl : -(n : Int) < x) (hu : x < n) : ¬ (n : Int) ∣ x := by
  rintro ⟨k, rfl⟩
  rcases (by omega : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k) with h | rfl | h
  · have : (n : Int) * (-k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have e : (n : Int) * (-k - 1) = -(n * k) - n := by rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega
  · simp at hx
  · have : (n : Int) * (k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have e : (n : Int) * (k - 1) = n * k - n := by rw [Int.mul_sub, Int.mul_one]
    omega

/-- Sixteen times an odd number between `-n` and `n` is no multiple of an odd `n`. -/
theorem not_dvd_16odd {n : Nat} (hn : n % 2 = 1) {x : Int} (hx : x % 2 = 1) (hl : -(n : Int) < x) (hu : x < n) :
    ¬ (n : Int) ∣ 16 * x := fun h => not_dvd_odd hx hl hu (dvd_of_dvd_two_pow hn 4 (by simpa using h))

end

section
variable {C : Curve}

/-- Multiples of a point of prime order with distinct abscissas. -/
theorem afx_zmul_ne (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {a b : Int} (ha : ¬ (C.n : Int) ∣ a) (hb : ¬ (C.n : Int) ∣ b) (hd : ¬ (C.n : Int) ∣ a - b)
    (hs : ¬ (C.n : Int) ∣ a + b) : afx (zmul a P) ≠ afx (zmul b P) := by
  intro hx
  have hca := hC.onCurve_zmul hP a
  have hcb := hC.onCurve_zmul hP b
  generalize hA : zmul a P = A at hx hca
  generalize hB : zmul b P = B' at hx hcb
  cases A with
  | infinity => exact ha (by simpa using Window5.zmul_dvd hC hO hP hP0 (hA.trans (Window5.zmul_zero' P).symm))
  | affine x y =>
    cases B' with
    | infinity => exact hb (by simpa using Window5.zmul_dvd hC hO hP hP0 (hB.trans (Window5.zmul_zero' P).symm))
    | affine x' y' =>
      obtain rfl : x = x' := hx
      have e : y' = y ∨ y' = -y := by
        simp only [onCurve, decide_eq_true_eq] at hca hcb
        by_cases e1 : y' = y
        · exact .inl e1
        by_cases e2 : y' = -y
        · exact .inr e2
        have h1 : y' - y ≠ 0 := fun h0 => e1 (by grind)
        have h2 : y' + y ≠ 0 := fun h0 => e2 (by grind)
        exact absurd (by grind) (hC.mul_ne_zero h1 h2)
      rcases e with e | e
      · subst e; exact hd (Window5.zmul_dvd hC hO hP hP0 (hA.trans hB.symm))
      · have : zmul a P = zmul (-b) P := by
          rw [zmul_neg, hA, hB, e]; show _ = Point.affine x (- -y); rw [Lean.Grind.AddCommGroup.neg_neg]
        have := Window5.zmul_dvd hC hO hP hP0 this
        exact hs (by rwa [Int.sub_neg] at this)

/-- A multiple that is not one of `n` is not the point at infinity. -/
theorem zmul_ne_inf (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    {a : Int} (ha : ¬ (C.n : Int) ∣ a) : zmul a P ≠ .infinity := fun h =>
  ha (by simpa using Window5.zmul_dvd hC hO hP hP0 (h.trans (Window5.zmul_zero' P).symm))

/-- Minus the double of a multiple. -/
theorem dneg_zmul (hC : Law C) {P : Point C} (hP : onCurve C P = true) (a : Int) :
    dneg (zmul a P) = zmul (-2 * a) P := by
  rw [dneg, hC.add_zmul hP, ← zmul_neg]
  congr 1; omega

theorem dneg4_zmul (hC : Law C) {P : Point C} (hP : onCurve C P = true) (a : Int) :
    dneg (dneg (dneg (dneg (zmul a P)))) = zmul (16 * a) P := by
  rw [dneg_zmul hC hP, dneg_zmul hC hP, dneg_zmul hC hP, dneg_zmul hC hP]
  congr 1; omega

/-- The window on column `23 - t`, for `1 ≤ t ≤ 22`: sixteen times the chain's point is neither the point at
infinity nor of the column's abscissa. -/
theorem win_exc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int} (hd : DigOk d) {t : Nat} (h1 : 1 ≤ t) (ht : t ≤ 22) :
    dneg (dneg (dneg (dneg (zmul (acc d t) P)))) ≠ .infinity ∧
      afx (dneg (dneg (dneg (dneg (zmul (acc d t) P))))) ≠ afx (zmul (colv d (23 - t)) P) := by
  rw [dneg4_zmul hC hP]
  have ho := acc_odd hd t h1 (by omega)
  have hco := colv_odd hd (c := 23 - t) (by omega)
  obtain ⟨al, au⟩ := acc_bound hd t (by omega)
  obtain ⟨cl, cu⟩ := colv_bound hd (c := 23 - t) (by omega)
  have h16 : (16 : Int) ^ t ≤ 16 ^ 22 := by
    rw [show (16 : Int) ^ t = ((16 ^ t : Nat) : Int) by simp, show (16 : Int) ^ 22 = ((16 ^ 22 : Nat) : Int) by simp]
    exact Int.ofNat_le.2 (Nat.pow_le_pow_right (by decide) ht)
  have hG : GG * (16 ^ t - 1) ≤ GG * (16 ^ 22 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
  have hN : (N381 : Int) ≤ C.n := by exact_mod_cast hn
  have hb : GG * 16 * (16 ^ 22 - 1) + 15 * GG < N381 := by decide
  have ha : ¬ (C.n : Int) ∣ 16 * acc d t := not_dvd_16odd hno ho (by omega) (by omega)
  refine ⟨zmul_ne_inf hC hO hP hP0 ha, afx_zmul_ne hC hO hP hP0 ha
    (not_dvd_odd hco (by simp only [GG, W1, W2, W3, N381] at *; omega) (by simp only [GG, W1, W2, W3, N381] at *; omega)) ?_ ?_⟩
  · exact not_dvd_odd (by omega) (by simp only [GG, W1, W2, W3, N381] at *; omega) (by simp only [GG, W1, W2, W3, N381] at *; omega)
  · exact not_dvd_odd (by omega) (by simp only [GG, W1, W2, W3, N381] at *; omega) (by simp only [GG, W1, W2, W3, N381] at *; omega)

/-- A part's multiple in column `c`. -/
def ent (d : Nat → Nat → Int) (c j : Nat) : Int := if j = 0 then d c 0 else if j = 1 then W1 * d c 1 else
  if j = 2 then W2 * d c 2 else W3 * d c 3

/-- A column's four entries, as the group adds them: the pairs have distinct abscissas, and so have the pairs' sums,
which add to the column's multiple. -/
theorem grp_exc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
    (hn : N381 ≤ C.n) (hno : C.n % 2 = 1) {d : Nat → Nat → Int} (hd : DigOk d) {c : Nat} (hc : c < 24)
    {x y : Nat → Fe C} (hE : ∀ j < 4, zmul (ent d c j) P = .affine (x j) (y j)) :
    x 0 ≠ x 1 ∧ x 2 ≠ x 3 ∧
      afx (Spec.Weierstrass.add (.affine (x 0) (y 0)) (.affine (x 1) (y 1))) ≠
        afx (Spec.Weierstrass.add (.affine (x 2) (y 2)) (.affine (x 3) (y 3))) ∧
      Spec.Weierstrass.add (Spec.Weierstrass.add (.affine (x 0) (y 0)) (.affine (x 1) (y 1)))
        (Spec.Weierstrass.add (.affine (x 2) (y 2)) (.affine (x 3) (y 3))) = zmul (colv d c) P := by
  obtain ⟨o0, a0, b0⟩ := hd c hc 0 (by decide)
  obtain ⟨o1, a1, b1⟩ := hd c hc 1 (by decide)
  obtain ⟨o2, a2, b2⟩ := hd c hc 2 (by decide)
  obtain ⟨o3, a3, b3⟩ := hd c hc 3 (by decide)
  have hN : (N381 : Int) ≤ C.n := by exact_mod_cast hn
  have e0 := hE 0 (by decide); have e1 := hE 1 (by decide); have e2 := hE 2 (by decide); have e3 := hE 3 (by decide)
  simp only [ent, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 2 by decide] at e0 e1 e2 e3
  rw [← e0, ← e1, ← e2, ← e3, hC.add_zmul hP, hC.add_zmul hP, hC.add_zmul hP]
  -- each claim: odd, or a power of two times odd, and below `n`
  have sm : ∀ {z : Int}, z % 2 = 1 → -(15 * GG) ≤ z → z ≤ 15 * GG → ¬ (C.n : Int) ∣ z := fun ho hl hu =>
    not_dvd_odd ho (by simp only [GG, W1, W2, W3, N381] at *; omega) (by simp only [GG, W1, W2, W3, N381] at *; omega)
  have p96 : ∀ {z : Int}, z % 2 = 1 → -(15 * GG) ≤ z → z ≤ 15 * GG → ¬ (C.n : Int) ∣ W1 * z := fun ho hl hu h =>
    sm ho hl hu (dvd_of_dvd_two_pow hno 96 (by rw [← w1_eq]; exact h))
  have p192 : ∀ {z : Int}, z % 2 = 1 → -(15 * GG) ≤ z → z ≤ 15 * GG → ¬ (C.n : Int) ∣ W2 * z := fun ho hl hu h =>
    sm ho hl hu (dvd_of_dvd_two_pow hno 192 (by rw [← w2_eq]; exact h))
  have e3' : ∀ z : Int, W3 * z = W2 * (W1 * z) := fun z => by
    simp only [W1, W2, W3]; omega
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · refine afx_zmul_ne hC hO hP hP0 (sm o0 (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega))
      (p96 o1 (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)) ?_ ?_ (by rw [e0, e1]; exact h)
    · exact sm (by simp only [W1]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
    · exact sm (by simp only [W1]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
  · rw [e3'] at e3
    refine afx_zmul_ne hC hO hP hP0 (b := W2 * (W1 * d c 3)) (p192 o2 (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega))
      ?_ ?_ ?_ (by rw [e2, e3]; exact h)
    · exact fun h => p96 o3 (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
        (dvd_of_dvd_two_pow hno 192 (by rw [← w2_eq]; exact h))
    · rw [← Int.mul_sub]
      exact p192 (by simp only [W1]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
    · rw [← Int.mul_add]
      exact p192 (by simp only [W1]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
  · rw [e3']
    refine afx_zmul_ne hC hO hP hP0 (sm (by simp only [W1]; omega) (by simp only [GG, W1, W2, W3]; omega)
      (by simp only [GG, W1, W2, W3]; omega)) ?_ ?_ ?_
    · rw [← Int.mul_add]
      exact p192 (by simp only [W1]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
    · exact sm (by simp only [W1, W2]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
    · exact sm (by simp only [W1, W2]; omega) (by simp only [GG, W1, W2, W3]; omega) (by simp only [GG, W1, W2, W3]; omega)
  · congr 1; simp only [colv]; omega

end

end VG.Proof.Fe48.X86_64.P384Chain
