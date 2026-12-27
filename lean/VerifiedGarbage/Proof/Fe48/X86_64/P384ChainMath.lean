module

public import VerifiedGarbage.Proof.Weierstrass.Tree
public import VerifiedGarbage.Proof.Weierstrass.JacAdd
public import VerifiedGarbage.Proof.Weierstrass.WinJacMath
public import VerifiedGarbage.Proof.Weierstrass.HambSafe

/-!
# P-384's run-time comb: the columns' multiples

Column `c < 24` of the comb is the sum of four table entries, one a part: `d c j · 2^(96 j) P` with an odd digit
`|d c j| ≤ 15` (`colv`). The chain takes the columns from the top: after `t` of them it holds `acc t` times `P`, and
the next window gives `16 acc t + colv (23 - t)` (`acc`). Every addition but the last has distinct abscissas:
the multiples are odd or sixteen times odd, and below `n` (`acc_bound`). The group's sums likewise.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Chain

open Spec.Weierstrass VG.Proof.Weierstrass

/-- `2^96`, `2^192` and `2^288`. -/
def W1 : Int := 79228162514264337593543950336
def W2 : Int := 6277101735386680763835789423207666416102355444464034512896
def W3 : Int := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056

/-- Column `c`'s multiple. -/
def colv (d : Nat → Nat → Int) (c : Nat) : Int := d c 0 + W1 * d c 1 + W2 * d c 2 + W3 * d c 3

/-- The top `t` columns' multiple. -/
def acc (d : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | t + 1 => 16 * acc d t + colv d (23 - t)

/-- A bound below `2^381`. -/
def N381 : Nat :=
  4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788352

section
variable {d : Nat → Nat → Int}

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

/-- A part's multiple in column `c`. -/
def ent (d : Nat → Nat → Int) (c j : Nat) : Int := if j = 0 then d c 0 else if j = 1 then W1 * d c 1 else
  if j = 2 then W2 * d c 2 else W3 * d c 3

end

end VG.Proof.Fe48.X86_64.P384Chain
