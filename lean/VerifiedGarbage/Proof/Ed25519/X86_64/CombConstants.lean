module

public import VerifiedGarbage.Proof.Ed25519.HComb
public import VerifiedGarbage.Impl.Ed25519.X86_64.CombTable
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring

/-!
# The comb's sums as x86-64 accumulates them

The tables, the chunks and their sum are `Proof/Ed25519/HComb.lean`'s, which x86-64's proofs name in
their own namespace. `combVal` is the accumulated point's multiple of `B` after each step of
`Comb.lean`'s loop, and `zval` that of each of the two points of `CombZmm.lean`'s.
-/

@[expose] public section

namespace VG.Proof.Ed25519.X86_64

open VG.Spec.Ed25519 VG.Impl.Ed25519.X86_64 VG.Proof.Ed25519 Edwards

export VG.Proof.Ed25519 (negCached negCached_cache)
export VG.Proof.Ed25519.HComb (combStartVal combStart_ok combEntry_ok mag chunk chunk_lt dig colVal accVal
  accVal_sum bit)

set_option exponentiation.threshold 1024

/-- The first bit of the chunk of step `c < 52`: comb `c % 13`'s in round `c / 13`. -/
def combPos (c : Nat) : Nat := 20 * (c % 13) + (3 - c / 13)

/-- The accumulated point's multiple of `B` after `c` steps. -/
def combVal (S : Nat) : Nat → ℤ
  | 0 => combStartVal
  | c + 1 => (if c % 13 = 0 then 2 * combVal S c else combVal S c) + dig (c % 13) (chunk S (combPos c))

private theorem colVal_succ (S j c : Nat) : colVal S j (c + 1) = colVal S j c + dig c (chunk S (20 * c + j)) := rfl

private theorem combVal_col (S r : Nat) : ∀ k < 13,
    combVal S (13 * r + (k + 1)) = 2 * combVal S (13 * r) + colVal S (3 - r) (k + 1)
  | 0, _ => by
    rw [← Nat.add_assoc, combVal, ite_eq_left (by omega_arith), combPos, colVal, colVal,
      show 13 * r % 13 = 0 by omega_arith, show 13 * r / 13 = r by omega_arith]
    ring
  | k + 1, h => by
    rw [← Nat.add_assoc, combVal, ite_eq_right (by omega_arith), combVal_col S r k (by omega_arith), combPos,
      colVal_succ S _ (k + 1), show (13 * r + (k + 1)) % 13 = k + 1 by omega_arith,
      show (13 * r + (k + 1)) / 13 = r by omega_arith]
    ring

private theorem combVal_round (S : Nat) : ∀ r, combVal S (13 * r) = accVal S r
  | 0 => rfl
  | r + 1 => by
    rw [show 13 * (r + 1) = 13 * r + (12 + 1) by omega_arith, combVal_col S r 12 (by decide), combVal_round S r]
    rfl

/-- **The comb's sum**: the 52 steps leave `[S] B`. -/
theorem combVal_sum {S : Nat} (hS : S < 2 ^ 256) : combVal S 52 • baseAff = (S : ℤ) • baseAff := by
  rw [show 52 = 13 * 4 from rfl, combVal_round, accVal_sum hS]

/-! ## Two accumulated points -/

/-- The multiple of `B` that both points start at: `4 / 3` of `combStartVal`, modulo the group's order. -/
def combStart2Val : Nat := 3920044687721642032568809388314955213501686638372144848868636088468528802027

private theorem start2_check : HComb.same combStart2Aff (pointMul combStart2Val basePoint) = true := by decide +kernel

theorem combStart2_ok : Rep combStart2 ((combStart2Val : ℤ) • baseAff) := by
  rw [natCast_zsmul]
  exact HComb.same_rep (pointMul_rep combStart2Val basePoint_rep) start2_check

/-- The first bit of the chunk of step `j < 26` in the point that starts with round `a`. -/
def zpos (a j : Nat) : Nat := 20 * (j % 13) + (a - 2 * (j / 13))

/-- The multiple of `B` of the point that starts with round `a`, after `j` steps. -/
def zval (S a : Nat) : Nat → ℤ
  | 0 => combStart2Val
  | j + 1 => (if j = 13 then 4 * zval S a j else zval S a j) + dig (j % 13) (chunk S (zpos a j))

private theorem zval_lo (S a : Nat) : ∀ k ≤ 13, zval S a k = combStart2Val + colVal S a k
  | 0, _ => by rw [zval, colVal, add_zero]
  | k + 1, h => by
    rw [zval, ite_eq_right (by omega_arith), zval_lo S a k (by omega_arith), zpos, colVal,
      show k % 13 = k by omega_arith, show a - 2 * (k / 13) = a by omega_arith]
    ring

private theorem zval_hi (S a : Nat) : ∀ k < 13,
    zval S a (13 + (k + 1)) = 4 * zval S a 13 + colVal S (a - 2) (k + 1)
  | 0, _ => by
    rw [← Nat.add_assoc, zval, ite_eq_left (by rfl), zpos, colVal, colVal]
    simp only [Nat.reduceMod, Nat.reduceDiv, Nat.mul_zero, Nat.mul_one]
    ring
  | k + 1, h => by
    rw [← Nat.add_assoc, zval, ite_eq_right (by omega_arith), zval_hi S a k (by omega_arith), zpos,
      colVal_succ S _ (k + 1), show (13 + (k + 1)) % 13 = k + 1 by omega_arith,
      show (13 + (k + 1)) / 13 = 1 by omega_arith]
    ring

private theorem start2_cong : ((12 * combStart2Val : ℤ) - 2 ^ 4 * combStartVal) % L = 0 := by decide +kernel

/-- **The sum of the two points**: the first, doubled, plus the second is `[S] B`. -/
theorem zval_sum {S : Nat} (hS : S < 2 ^ 256) : (2 * zval S 3 26 + zval S 2 26) • baseAff = (S : ℤ) • baseAff := by
  rw [← accVal_sum hS]
  refine HComb.smul_congr ?_
  rw [show 26 = 13 + (12 + 1) from rfl, zval_hi S 3 12 (by decide), zval_hi S 2 12 (by decide),
    zval_lo S 3 13 (Nat.le_refl _), zval_lo S 2 13 (Nat.le_refl _)]
  simp only [accVal, Nat.reduceSub, Nat.reduceAdd]
  have key : 2 * (4 * (combStart2Val + colVal S 3 13) + colVal S 1 13) + (4 * (combStart2Val + colVal S 2 13) +
      colVal S 0 13) - (2 * (2 * (2 * (2 * (combStartVal : ℤ) + colVal S 3 13) + colVal S 2 13) + colVal S 1 13) +
      colVal S 0 13) = 12 * combStart2Val - 2 ^ 4 * combStartVal := by ring
  rw [key]
  exact Int.dvd_of_emod_eq_zero start2_cong

end VG.Proof.Ed25519.X86_64
