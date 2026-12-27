module

public import VerifiedGarbage.Proof.Divstep.BatchBasic
public import Mathlib.Data.Int.ModEq
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Divsteps in batches

The divstep with its transition matrix (`mstep`, as J. Harrison's
`divstep_mat`): from the identity, `n` steps give `(d, f, g)` of `divsteps`
(`msteps_dfg`) and `(u, v, q, r)` with `2^n f_n = u f + v g`,
`2^n g_n = q f + r g` (`msteps_mat`), entries at most `2^n` (`msteps_bound`).
They read only `d` and `g mod 2`, so `n` steps on `f`, `g` taken modulo
`2^N` (`n ≤ N`) give the same `d` and matrix: a batch runs on
the low words and its matrix updates the whole numbers.
-/

@[expose] public section

namespace VG.Proof.Divstep

theorem mstep_d (t : MSt) : |(mstep t).d| ≤ |t.d| + 2 := by
  have := abs_nonneg t.d
  have := le_abs_self t.d
  have := neg_abs_le t.d
  unfold mstep; split <;> simp only <;> rw [abs_le'] <;> constructor <;>
    omega_arith

theorem msteps_d (t : MSt) : ∀ n, |(msteps n t).d| ≤ |t.d| + 2 * n
  | 0 => by simp [msteps]
  | n + 1 => by
    rw [msteps_succ]
    have := mstep_d (msteps n t)
    have := msteps_d t n
    push_cast
    omega_arith

/-- The matrix: `2^k f = u f₀ + v g₀`, `2^k g = q f₀ + r g₀` is kept, with `k + 1`,
by a step from an odd `f`. -/
def MSt.rel (t : MSt) (k : Nat) (f₀ g₀ : Int) : Prop :=
  2 ^ k * t.f = t.u * f₀ + t.v * g₀ ∧ 2 ^ k * t.g = t.q * f₀ + t.r * g₀

theorem mstep_rel {t : MSt} {k : Nat} {f₀ g₀ : Int} (hf : t.f % 2 = 1) (h : t.rel k f₀ g₀) :
    (mstep t).rel (k + 1) f₀ g₀ := by
  obtain ⟨h1, h2⟩ := h
  unfold mstep MSt.rel
  split
  · rename_i hc
    simp only
    have e : 2 * ((t.g - t.f) / 2) = t.g - t.f := Int.mul_ediv_cancel' (by omega_using [hf, hc])
    constructor
    · rw [Int.pow_succ]; rw [Int.mul_right_comm, h2, Int.add_mul]; simp only [Int.mul_assoc, Int.mul_comm]
    · rw [Int.pow_succ, Int.mul_assoc, e]; rw [Int.mul_sub, h2, h1]; simp only [Int.sub_mul]; omega_using []
  · rename_i hc
    simp only
    rcases Int.emod_two_eq_zero_or_one t.g with hg | hg
    · rw [hg]
      have e : 2 * ((t.g + 0 * t.f) / 2) = t.g := by rw [Int.zero_mul, Int.add_zero]; exact Int.mul_ediv_cancel' (by omega_using [hg])
      constructor
      · rw [Int.pow_succ]; rw [Int.mul_right_comm, h1, Int.add_mul]; simp only [Int.mul_assoc, Int.mul_comm]
      · rw [Int.pow_succ, Int.mul_assoc, e]; simpa using h2
    · rw [hg]
      have e : 2 * ((t.g + 1 * t.f) / 2) = t.g + t.f := by rw [Int.one_mul]; exact Int.mul_ediv_cancel' (by omega_using [hf, hg])
      constructor
      · rw [Int.pow_succ]; rw [Int.mul_right_comm, h1, Int.add_mul]; simp only [Int.mul_assoc, Int.mul_comm]
      · rw [Int.pow_succ, Int.mul_assoc, e]; rw [Int.mul_add, h2, h1]; simp only [Int.add_mul, Int.one_mul]; omega_using []

/-- `n` steps from the identity: `2^n f_n = u f + v g`, `2^n g_n = q f + r g`. -/
theorem msteps_mat {d f g : Int} (hf : f % 2 = 1) (n : Nat) :
    (msteps n (MSt.init d f g)).rel n f g := by
  induction n with
  | zero => simp [MSt.rel, MSt.init, msteps]
  | succ n ih =>
    rw [msteps_succ]
    exact mstep_rel (msteps_f_odd (t := MSt.init d f g) hf n) ih

/-- The matrix's rows have `|u| + |v| ≤ 2^n` and `|q| + |r| ≤ 2^n` after `n` steps
from the identity. -/
def MSt.bnd (t : MSt) (n : Nat) : Prop := |t.u| + |t.v| ≤ 2 ^ n ∧ |t.q| + |t.r| ≤ 2 ^ n

theorem mstep_bnd {t : MSt} {n : Nat} (h : t.bnd n) : (mstep t).bnd (n + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hb : ∀ b : Int, (b = 0 ∨ b = 1) → ∀ x : Int, |b * x| ≤ |x| := fun b hb x => by
    rcases hb with rfl | rfl <;> simp
  have twice (x : Int) : |2*x| = 2*|x| := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, abs_of_nonneg (by omega_using [hx])]
    · rw [abs_of_neg (by omega_using [hx] : x < 0), abs_of_neg (by omega_using [hx] : 2*x < 0)]; omega_using []
  have hg := Int.emod_two_eq_zero_or_one t.g
  unfold mstep MSt.bnd
  rw [Int.pow_succ]
  split
  · simp only
    refine ⟨?_, ?_⟩
    · rw [twice, twice]; omega_using [h2]
    · have hq := abs_add_le t.q (-t.u); have hr := abs_add_le t.r (-t.v)
      simp only [← sub_eq_add_neg, abs_neg] at hq hr; omega
  · simp only
    refine ⟨?_, ?_⟩
    · rw [twice, twice]; omega_using [h1]
    · have := abs_add_le t.q (t.g % 2 * t.u); have := abs_add_le t.r (t.g % 2 * t.v)
      have := hb _ hg t.u; have := hb _ hg t.v; omega

theorem msteps_bnd (d f g : Int) : ∀ n, (msteps n (MSt.init d f g)).bnd n
  | 0 => by simp only [MSt.bnd, MSt.init, msteps]; decide
  | n + 1 => by rw [msteps_succ]; exact mstep_bnd (msteps_bnd d f g n)

end VG.Proof.Divstep
