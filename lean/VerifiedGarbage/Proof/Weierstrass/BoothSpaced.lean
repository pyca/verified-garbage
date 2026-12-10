module

public import VerifiedGarbage.Proof.Weierstrass.Booth
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Booth's digits for a comb of spaced tables

A comb whose table `j` holds `[m 2^(w st j)]G` adds, at its iteration `j`,
Booth's digit `st j + wo` of `k` (`bdig`) at the place `2^(w st j)`: the
digits of every `st`-th window from window `wo`. Its partial sums are
`spart j = Σ_{i<j} d_(st i + wo) 2^(w st i)` (`spart`), and the entry it adds
is `[d 2^(w st j)]G` (`sentry_eq`). For `st = 1`, `wo = 0` this is the comb of
`Booth.lean` (`spart_one`). Two combs of every other window make up the
scalar (`bpart_halves`): `[k]G = [E]G + 2^w [O]G` for the sums `E` of the
even windows and `O` of the odd ones.

The additions never meet equal points when the sums below a digit are never
congruent to its term modulo `n` (`SNe`): for `st = 1` that is `booth_ne`
(`sne_one`); for spaced tables the sums below are smaller than any term
above them (`spart_abs_le`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- The digits' sum below iteration `j` of a comb of tables `st` windows
apart, from window `wo`. -/
def spart (w st wo k : Nat) : Nat → Int
  | 0 => 0
  | j + 1 => spart w st wo k j + bdig w k (st * j + wo) * ((2 ^ (w * st * j) : Nat) : Int)

/-- The point of iteration `j`'s digit at its place: the entry of its
magnitude in table `j`, reflected where its window's top bit is set. -/
def sentry (C : Curve) (w st wo k j : Nat) : Point C :=
  if bcar w k (st * j + wo + 1) = 1 then negPt (combPtW C (w * st) j (bmag w k (st * j + wo)))
  else combPtW C (w * st) j (bmag w k (st * j + wo))

/-- The entry of a digit's magnitude at any place `E`, reflected for a
negative digit, is the digit's multiple at that place. -/
theorem bentryAt_eq {w : Nat} (hw : 1 ≤ w) (k i E : Nat) (hP : 0 < E) :
    (if bcar w k (i + 1) = 1 then negPt (mul (bmag w k i * E) (G C)) else mul (bmag w k i * E) (G C)) =
      zmul (bdig w k i * (E : Int)) (G C) := by
  unfold zmul
  rcases bdig_cases hw k i with ⟨h1, -, h⟩ | ⟨h0, h⟩
  · have hm : bmag w k i = 2 ^ w - (combWin w k i + bcar w k i) := by
      unfold bmag; rw [h, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [h1, ↓reduceIte]
    rw [h, ← hm]
    by_cases h0 : bmag w k i = 0
    · rw [h0]
      simp only [Int.natCast_zero, Int.neg_zero, Int.zero_mul, Int.le_refl, ↓reduceIte,
        Int.toNat_zero, Nat.zero_mul]
      rw [show mul 0 (G C) = .infinity by rw [Spec.Weierstrass.mul]; simp]
      rfl
    · have e : -(-((bmag w k i : Nat) : Int) * (E : Int)) = ((bmag w k i * E : Nat) : Int) := by
        rw [Int.neg_mul, Int.neg_neg, Int.natCast_mul]
      have hneg : ¬ (0 ≤ -((bmag w k i : Nat) : Int) * (E : Int)) := by
        rw [Int.neg_mul, ← Int.natCast_mul]
        have : 0 < bmag w k i * E := Nat.mul_pos (by omega_using [h0]) hP
        omega_using [this]
      simp only [hneg, ↓reduceIte]
      rw [e, Int.toNat_natCast]
  · have hm : bmag w k i = combWin w k i + bcar w k i := by
      unfold bmag; rw [h, Int.natAbs_natCast]
    simp only [h0, Nat.zero_ne_one, ↓reduceIte]
    rw [h, ← hm, ← Int.natCast_mul]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]

theorem sentry_eq {w : Nat} (hw : 1 ≤ w) (st wo k j : Nat) :
    sentry C w st wo k j = zmul (bdig w k (st * j + wo) * ((2 ^ (w * st * j) : Nat) : Int)) (G C) := by
  rw [← bentryAt_eq hw k _ _ (Nat.two_pow_pos _)]
  rfl

theorem spart_zero (w st wo k : Nat) : spart w st wo k 0 = 0 := rfl

/-- `[spart (j + 1)]G` from the sum below `j` and the entry `j`. -/
theorem spart_succ_pt (hC : Law C) (hG : onCurve C (G C) = true) {w : Nat} (hw : 1 ≤ w)
    (st wo k j : Nat) :
    zmul (spart w st wo k (j + 1)) (G C) =
      Spec.Weierstrass.add (zmul (spart w st wo k j) (G C)) (sentry C w st wo k j) := by
  rw [sentry_eq hw, hC.add_zmul hG]
  rfl

theorem spart_succ (w st wo k j : Nat) :
    spart w st wo k (j + 1) = spart w st wo k j + bdig w k (st * j + wo) * ((2 ^ (w * st * j) : Nat) : Int) :=
  rfl

/-- With `st = 1` and `wo = 0`, the sums of `Booth.lean`. -/
theorem spart_one (w k : Nat) : ∀ j, spart w 1 0 k j = bpart w k j
  | 0 => by rw [bpart_zero]; rfl
  | j + 1 => by rw [spart_succ, spart_one w k j, bpart_succ, Nat.one_mul, Nat.add_zero, Nat.mul_one]

theorem sentry_one (w k j : Nat) : sentry C w 1 0 k j = bentry C w k j := by
  simp only [sentry, bentry, Nat.one_mul, Nat.add_zero, Nat.mul_one]

/-- Two combs of every other window, from windows `0` and `1`, make up the
sum of the first `2 J + 1` windows: the even ones' `J + 1` and `2^w` times
the odd ones' `J`. -/
theorem bpart_halves (w k : Nat) : ∀ J,
    bpart w k (2 * J + 1) = spart w 2 0 k (J + 1) + ((2 ^ w : Nat) : Int) * spart w 2 1 k J
  | 0 => by
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, bpart_succ, bpart_zero, spart_succ]
    simp [spart]
  | J + 1 => by
    have ih := bpart_halves w k J
    rw [show 2 * (J + 1) + 1 = (2 * J + 1) + 1 + 1 by omega_using [], bpart_succ, bpart_succ, ih,
      spart_succ w 2 0 k (J + 1), spart_succ w 2 1 k J]
    have e1 : 2 * (J + 1) + 0 = 2 * J + 1 + 1 := by omega_using []
    have e2 : 2 * J + 1 = 2 * J + 1 := rfl
    have p1 : w * (2 * J + 1) = w + w * 2 * J := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega_using []
    have p2 : w * (2 * J + 1 + 1) = w * 2 * (J + 1) := by rw [Nat.mul_assoc]; congr 1
    rw [e1, p1, p2, Nat.pow_add]
    push_cast
    grind

/-- What a comb of spaced tables needs of its digits: for every nonzero
digit after the first, the sum below it is not its term, as multiples of `G`. -/
def SNe (C : Curve) (w st wo J k : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < J → bmag w k (st * j + wo) ≠ 0 →
    zmul (spart w st wo k j) (G C) ≠ zmul (bdig w k (st * j + wo) * ((2 ^ (w * st * j) : Nat) : Int)) (G C)

/-- For `st = 1`, `wo = 0`, from `BoothOk`. -/
theorem sne_one (hC : Law C) (hG : onCurve C (G C) = true) {w J kmax : Nat} (hB : BoothOk C w J kmax)
    (hw : 1 ≤ w) {k : Nat} (hk : k < kmax) : SNe C w 1 0 J k := by
  intro j hj hjn hm
  rw [spart_one, Nat.one_mul, Nat.add_zero, Nat.mul_one]
  rw [Nat.one_mul, Nat.add_zero] at hm
  exact booth_ne hC hG hB.n hB.n0 hB.cop hB.safe hw hB.J2 hB.kmax hk hj hjn hm

/-- `|spart j| (2^(w st) - 1) ≤ 2^(w-1) (2^(w st j) - 1)`: the sum below
iteration `j` is at most `2^(w-1)` times a geometric sum. -/
theorem spart_abs_le {w : Nat} (hw : 1 ≤ w) (st wo k : Nat) : ∀ j,
    (spart w st wo k j).natAbs * (2 ^ (w * st) - 1) ≤ 2 ^ (w - 1) * (2 ^ (w * st * j) - 1)
  | 0 => by simp [spart]
  | j + 1 => by
    have ih := spart_abs_le hw st wo k j
    have hd := bmag_le hw k (st * j + wo)
    have hX := Nat.one_le_two_pow (n := w * st)
    have hXj := Nat.one_le_two_pow (n := w * st * j)
    have hp : 2 ^ (w * st * (j + 1)) = 2 ^ (w * st * j) * 2 ^ (w * st) := by
      rw [Nat.mul_succ, Nat.pow_add]
    have ht : (spart w st wo k (j + 1)).natAbs ≤
        (spart w st wo k j).natAbs + 2 ^ (w - 1) * 2 ^ (w * st * j) := by
      rw [spart_succ]
      refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ?_ _)
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ hd
    rw [hp]
    generalize 2 ^ (w * st) = X at hX ht ih
    generalize 2 ^ (w * st * j) = Y at hXj ht ih
    generalize 2 ^ (w - 1) = H at hd ht ih
    generalize (spart w st wo k (j + 1)).natAbs = A at ht
    generalize (spart w st wo k j).natAbs = B at ht ih
    obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega_using [hX]⟩
    obtain ⟨Y', rfl⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega_using [hXj]⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    have e : (Y' + 1) * (X' + 1) - 1 = Y' + (Y' + 1) * X' := by
      rw [Nat.mul_add, Nat.mul_one]; omega_using []
    rw [e]
    calc A * X' ≤ (B + H * (Y' + 1)) * X' := Nat.mul_le_mul_right _ ht
      _ = B * X' + H * ((Y' + 1) * X') := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ H * Y' + H * ((Y' + 1) * X') := Nat.add_le_add_right ih _
      _ = H * (Y' + (Y' + 1) * X') := by rw [Nat.mul_add]

/-- `spart j - d_wo` is a multiple of the tables' spacing `2^(w st)`, for `j ≥ 1`. -/
theorem spart_dvd (w st wo k : Nat) : ∀ j, 1 ≤ j →
    ((2 ^ (w * st) : Nat) : Int) ∣ spart w st wo k j - bdig w k wo
  | 0, h => absurd h (by decide)
  | 1, _ => ⟨0, by simp [spart]⟩
  | j + 2, _ => by
    obtain ⟨x, hx⟩ := spart_dvd w st wo k (j + 1) (by omega_using [])
    refine ⟨x + bdig w k (st * (j + 1) + wo) * ((2 ^ (w * st * j) : Nat) : Int), ?_⟩
    rw [spart_succ, show w * st * (j + 1) = w * st + w * st * j by rw [Nat.mul_succ]; omega_using [],
      Nat.pow_add, Int.natCast_mul]
    grind

/-- The two combs of every other window (`st = 2`) never meet equal points, for
every `k < kmax`: that of the even windows, of `J` tables, and that of the odd
ones, of one fewer. -/
def HalfOk (C : Curve) (w J kmax : Nat) : Prop :=
  ∀ k < kmax, SNe C w 2 0 J k ∧ SNe C w 2 1 (J - 1) k

end VG.Proof.Weierstrass
