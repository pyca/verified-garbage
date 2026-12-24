module

public import VerifiedGarbage.Proof.Divstep.BatchBasic
public import VerifiedGarbage.Proof.Divstep.Steps
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaLane
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Divstep.Packed
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Positivity

/-!
# The IFMA inversion's numbers

What a run of the IFMA inversion keeps between its updates: `(d, f, g)` are
the divsteps' (`f`, `g` up to a common sign, as each update negates them),
`c f ≡ 2^j x a` and `c g ≡ 2^j x b` modulo `m` after `j` updates from the seed
`c`, and `a`, `b` in `(-m, 2m)`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG.Proof.Divstep

/-- A divstep state with `f`, `g` negated. -/
def negF (t : MSt) : MSt := ⟨t.d, -t.f, -t.g, t.u, t.v, t.q, t.r⟩

theorem mstep_negF {t : MSt} (hf : t.f % 2 = 1) : mstep (negF t) = negF (mstep t) := by
  unfold mstep negF
  simp only
  have hg : (-t.g) % 2 = t.g % 2 := by omega
  rw [hg]
  split
  · rename_i h
    simp only [MSt.mk.injEq, true_and, and_true]
    omega
  · simp only [MSt.mk.injEq, true_and, and_true]
    rcases Int.emod_two_eq_zero_or_one t.g with h | h <;> rw [h] <;> omega

theorem msteps_negF : ∀ (n : Nat) {t : MSt}, t.f % 2 = 1 → msteps n (negF t) = negF (msteps n t)
  | 0, _, _ => rfl
  | n + 1, t, hf => by rw [msteps, msteps, mstep_negF hf, msteps_negF n (mstep_f_odd hf)]

/-- `g = 0` keeps `g` and `v` zero. -/
theorem msteps_g0 : ∀ (n : Nat) {t : MSt}, t.g = 0 → t.v = 0 → (msteps n t).g = 0 ∧ (msteps n t).v = 0
  | 0, _, hg, hv => ⟨hg, hv⟩
  | n + 1, t, hg, hv => by
    rw [msteps]
    refine msteps_g0 n ?_ ?_ <;> unfold mstep <;> simp only [hg, hv] <;> simp

/-- What a run keeps: `n` divsteps from `(1, m, x)`, `j` updates from the seed `c`. -/
structure RunOk (m x c : Int) (j n : Nat) (d f g a b : Int) : Prop where
  dfg : ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ divsteps n (1, m, x) = (d, σ * f, σ * g)
  fa : (c * f - 2 ^ j * x * a) % m = 0
  gb : (c * g - 2 ^ j * x * b) % m = 0
  a0 : -m < a
  a1 : a < 2 * m
  b0 : -m < b
  b1 : b < 2 * m
  zero : x = 0 → a = 0

/-- `|U a + V b| < 2^52 m` for a row of at most `2^51` and `a`, `b` in `(-m, 2m)`. -/
theorem row_rng {U V a b m : Int} (hR : U + V ≤ 2 ^ 51 ∧ U - V ≤ 2 ^ 51 ∧ V - U ≤ 2 ^ 51 ∧ -U - V ≤ 2 ^ 51) (ha0 : -m < a) (ha1 : a < 2 * m) (hb0 : -m < b)
    (hb1 : b < 2 * m) (hm : 0 < m) : -(2 ^ 52 * m) < U * a + V * b ∧ U * a + V * b < 2 ^ 52 * m := by
  have hUV : |U| + |V| ≤ 2 ^ 51 := by
    rcases abs_cases U with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases abs_cases V with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;> omega
  have ha : |a| ≤ 2 * m - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hb : |b| ≤ 2 * m - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have h1 : |U * a| ≤ |U| * (2 * m - 1) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have h2 : |V * b| ≤ |V| * (2 * m - 1) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h3 : |U * a + V * b| ≤ (|U| + |V|) * (2 * m - 1) := by
    have := abs_add_le (U * a) (V * b); nlinarith
  have h4 : (|U| + |V|) * (2 * m - 1) ≤ 2 ^ 51 * (2 * m - 1) :=
    mul_le_mul_of_nonneg_right hUV (by omega)
  have := abs_le.mp (h3.trans h4)
  constructor <;> nlinarith

/-- `k m ≡ 0 (mod 2^52)` for an odd `m` and `0 ≤ k < 2^52`: `k = 0`. -/
theorem k_zero {k m : Int} (hm : m % 2 = 1) (hk0 : 0 ≤ k) (hk1 : k < 2 ^ 52) (h : (k * m) % 2 ^ 52 = 0) : k = 0 := by
  have hc : Int.gcd (2 ^ 52) m = 1 := by
    rw [Int.gcd_comm]; exact Int.gcd_pow_right_of_gcd_eq_one (gcd_two hm)
  have hd : (2 : Int) ^ 52 ∣ k := Int.dvd_of_dvd_mul_left_of_gcd_one (Int.dvd_of_emod_eq_zero h) hc
  obtain ⟨e, he⟩ := hd
  omega

/-- The update's matrix: `2^(51 - N)` times `N` steps' from the identity. -/
theorem matOk_of (d f g : Int) {N : Nat} (hN : N ≤ 51) :
    MatOk (2 ^ (51 - N) * (msteps N (MSt.init d f g)).u) (2 ^ (51 - N) * (msteps N (MSt.init d f g)).v)
      (2 ^ (51 - N) * (msteps N (MSt.init d f g)).q) (2 ^ (51 - N) * (msteps N (MSt.init d f g)).r) := by
  rcases Nat.eq_zero_or_pos N with rfl | h1
  · simp only [msteps, MSt.init]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨b1, b2⟩ := msteps_bnd d f g N
  obtain ⟨l1, l2, l3, l4, -, -⟩ := msteps_lo d f g N
  set M := msteps N (MSt.init d f g)
  have e : (2 : Int) ^ (51 - N) * 2 ^ N = 2 ^ 51 := by rw [← pow_add, Nat.sub_add_cancel hN]
  have e2 : (2 : Int) ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1]
  have E0 : (0 : Int) < 2 ^ (51 - N) := by positivity
  have au := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg M.v)) b1)
  have av := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg M.u)) b1)
  have aq := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg M.r)) b2)
  have ar := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg M.q)) b2)
  have r0 : ∀ x y : Int, |x| + |y| ≤ 2 ^ N → x + y ≤ 2 ^ N ∧ x - y ≤ 2 ^ N ∧ y - x ≤ 2 ^ N ∧ -x - y ≤ 2 ^ N :=
    fun x y h => by
      rcases abs_cases x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases abs_cases y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;> omega
  obtain ⟨p1, p2, p3, p4⟩ := r0 _ _ b1
  obtain ⟨q1, q2, q3, q4⟩ := r0 _ _ b2
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> nlinarith

/-- An update keeps a run: `N ≤ 51` steps' matrix `M` times `E = 2^(51 - N)`,
`f, g := -E M (f, g) / 2^51`, `a, b := (-E M (a, b) + k m) / 2^52`. -/
theorem upd_run {m x c : Int} {j n N : Nat} {d f g a b f' g' a' b' : Int} (hm : m % 2 = 1) (hm0 : 0 < m)
    (h : RunOk m x c j n d f g a b) (hN : N ≤ 51)
    (hf' : 2 ^ 51 * f' = -(2 ^ (51 - N) * (msteps N (MSt.init d f g)).u * f +
      2 ^ (51 - N) * (msteps N (MSt.init d f g)).v * g))
    (hg' : 2 ^ 51 * g' = -(2 ^ (51 - N) * (msteps N (MSt.init d f g)).q * f +
      2 ^ (51 - N) * (msteps N (MSt.init d f g)).r * g))
    (ha' : ∃ k : Int, 0 ≤ k ∧ k < 2 ^ 52 ∧ 2 ^ 52 * a' = -(2 ^ (51 - N) * (msteps N (MSt.init d f g)).u * a +
      2 ^ (51 - N) * (msteps N (MSt.init d f g)).v * b) + k * m)
    (hb' : ∃ k : Int, 0 ≤ k ∧ k < 2 ^ 52 ∧ 2 ^ 52 * b' = -(2 ^ (51 - N) * (msteps N (MSt.init d f g)).q * a +
      2 ^ (51 - N) * (msteps N (MSt.init d f g)).r * b) + k * m) :
    RunOk m x c (j + 1) (n + N) (msteps N (MSt.init d f g)).d f' g' a' b' := by
  obtain ⟨σ, hσ, hD⟩ := h.dfg
  have hodd := (divsteps_odd (d := 1) (f := m) (g := x) (by decide) hm n).2
  rw [hD] at hodd
  have hf : f % 2 = 1 := by rcases hσ with rfl | rfl <;> simp only at hodd <;> omega
  obtain ⟨r1, r2⟩ := msteps_mat (d := d) (g := g) hf N
  set M := msteps N (MSt.init d f g) with hM
  set E : Int := 2 ^ (51 - N) with hE
  have e : E * 2 ^ N = 2 ^ 51 := by rw [hE, ← pow_add, Nat.sub_add_cancel hN]
  have ef : f' = -M.f := by
    have : 2 ^ 51 * f' = 2 ^ 51 * (-M.f) := by rw [hf']; linear_combination E * r1 - M.f * e
    exact Int.eq_of_mul_eq_mul_left (by decide) this
  have eg : g' = -M.g := by
    have : 2 ^ 51 * g' = 2 ^ 51 * (-M.g) := by rw [hg']; linear_combination E * r2 - M.g * e
    exact Int.eq_of_mul_eq_mul_left (by decide) this
  have hcop : Int.gcd m (2 ^ 51) = 1 := Int.gcd_pow_right_of_gcd_eq_one (gcd_two hm)
  obtain ⟨ka, ka0, ka1, hka⟩ := ha'
  obtain ⟨kb, kb0, kb1, hkb⟩ := hb'
  have dA : m ∣ c * f - 2 ^ j * x * a := Int.dvd_of_emod_eq_zero h.fa
  have dB : m ∣ c * g - 2 ^ j * x * b := Int.dvd_of_emod_eq_zero h.gb
  obtain ⟨b1, b2⟩ := msteps_bnd d f g N
  have mo := matOk_of d f g hN
  refine ⟨⟨-σ, by rcases hσ with rfl | rfl <;> simp, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [divsteps_add, hD]
    rcases hσ with rfl | rfl
    · rw [Int.one_mul, Int.one_mul, show divsteps N (d, f, g) = (M.d, M.f, M.g) from
        (msteps_dfg N (MSt.init d f g)).symm, ef, eg]
      simp
    · have := msteps_dfg N (negF (MSt.init d f g))
      rw [msteps_negF N hf] at this
      rw [neg_one_mul, neg_one_mul, show divsteps N (d, -f, -g) = (M.d, -M.f, -M.g) from this.symm, ef, eg]
      simp
  · have key : 2 ^ 51 * (c * f' - 2 ^ (j + 1) * x * a') = -E * M.u * (c * f - 2 ^ j * x * a) -
        E * M.v * (c * g - 2 ^ j * x * b) - 2 ^ j * x * ka * m := by
      linear_combination c * hf' - 2 ^ j * x * hka
    have hd : m ∣ 2 ^ 51 * (c * f' - 2 ^ (j + 1) * x * a') := by
      rw [key]
      exact Int.dvd_sub (Int.dvd_sub (dvd_mul_of_dvd_right dA _) (dvd_mul_of_dvd_right dB _)) (dvd_mul_left m _)
    exact Int.emod_eq_zero_of_dvd (Int.dvd_of_dvd_mul_right_of_gcd_one hd hcop)
  · have key : 2 ^ 51 * (c * g' - 2 ^ (j + 1) * x * b') = -E * M.q * (c * f - 2 ^ j * x * a) -
        E * M.r * (c * g - 2 ^ j * x * b) - 2 ^ j * x * kb * m := by
      linear_combination c * hg' - 2 ^ j * x * hkb
    have hd : m ∣ 2 ^ 51 * (c * g' - 2 ^ (j + 1) * x * b') := by
      rw [key]
      exact Int.dvd_sub (Int.dvd_sub (dvd_mul_of_dvd_right dA _) (dvd_mul_of_dvd_right dB _)) (dvd_mul_left m _)
    exact Int.emod_eq_zero_of_dvd (Int.dvd_of_dvd_mul_right_of_gcd_one hd hcop)
  · have := row_rng mo.r0 h.a0 h.a1 h.b0 h.b1 hm0
    nlinarith
  · have := row_rng mo.r0 h.a0 h.a1 h.b0 h.b1 hm0
    nlinarith
  · have := row_rng mo.r1 h.a0 h.a1 h.b0 h.b1 hm0
    nlinarith
  · have := row_rng mo.r1 h.a0 h.a1 h.b0 h.b1 hm0
    nlinarith
  · intro hx
    have ha0 := h.zero hx
    subst hx
    have hz := (divsteps_zero (t := (1, m, 0)) rfl n).1
    rw [hD] at hz
    have hg0 : g = 0 := by rcases hσ with rfl | rfl <;> simp only at hz <;> omega
    subst hg0
    have hv := (msteps_g0 N (t := MSt.init d f 0) rfl rfl).2
    rw [← hM] at hv
    rw [ha0, hv] at hka
    have := k_zero hm ka0 ka1 (by rw [show ka * m = 2 ^ 52 * a' by linear_combination -hka]; simp)
    subst this
    omega

theorem RunOk.f_odd {m x c : Int} {j n : Nat} {d f g a b : Int} (hm : m % 2 = 1)
    (h : RunOk m x c j n d f g a b) : f % 2 = 1 := by
  obtain ⟨σ, hσ, hD⟩ := h.dfg
  have hodd := (divsteps_odd (d := 1) (f := m) (g := x) (by decide) hm n).2
  rw [hD] at hodd
  rcases hσ with rfl | rfl <;> simp only at hodd <;> omega

theorem RunOk.fg_le {m x c : Int} {j n : Nat} {d f g a b : Int} (hm : m % 2 = 1) (hm0 : 0 < m) (hx0 : 0 ≤ x)
    (hx : x ≤ m) (h : RunOk m x c j n d f g a b) : (-m ≤ f ∧ f ≤ m) ∧ (-m ≤ g ∧ g ≤ m) := by
  obtain ⟨σ, hσ, hD⟩ := h.dfg
  have := divsteps_le (M := m) (d := 1) (f := m) (g := x) (by decide) hm (by rw [abs_of_pos hm0])
    (abs_le.mpr ⟨by omega, hx⟩) n
  rw [hD] at this
  obtain ⟨h1, h2⟩ := this
  rw [abs_le] at h1 h2
  rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h1 h2 <;> omega

theorem RunOk.d_le {m x c : Int} {j n : Nat} {d f g a b : Int} (h : RunOk m x c j n d f g a b) : -(1 + 2 * n) ≤ d ∧ d ≤ 1 + 2 * n := by
  obtain ⟨σ, -, hD⟩ := h.dfg
  have e := msteps_dfg n (MSt.init 1 m x)
  have b := msteps_d (MSt.init 1 m x) n
  rw [show ((MSt.init 1 m x).d, (MSt.init 1 m x).f, (MSt.init 1 m x).g) = (1, m, x) from rfl, hD] at e
  rw [(Prod.mk.inj e).1] at b
  simp only [MSt.init, abs_one] at b
  exact abs_le.mp b

/-- The next `f`, `g` of an update: the steps' own, negated. -/
theorem fg_next {d f g f' g' : Int} {N : Nat} (hf : f % 2 = 1) (hN : N ≤ 51)
    (hf' : 2 ^ 51 * f' = -(2 ^ (51 - N) * (msteps N (MSt.init d f g)).u * f +
      2 ^ (51 - N) * (msteps N (MSt.init d f g)).v * g))
    (hg' : 2 ^ 51 * g' = -(2 ^ (51 - N) * (msteps N (MSt.init d f g)).q * f +
      2 ^ (51 - N) * (msteps N (MSt.init d f g)).r * g)) :
    f' = -(msteps N (MSt.init d f g)).f ∧ g' = -(msteps N (MSt.init d f g)).g := by
  obtain ⟨r1, r2⟩ := msteps_mat (d := d) (g := g) hf N
  set M := msteps N (MSt.init d f g)
  have e : (2 : Int) ^ (51 - N) * 2 ^ N = 2 ^ 51 := by rw [← pow_add, Nat.sub_add_cancel hN]
  constructor
  · have : 2 ^ 51 * f' = 2 ^ 51 * (-M.f) := by rw [hf']; linear_combination 2 ^ (51 - N) * r1 - M.f * e
    exact Int.eq_of_mul_eq_mul_left (by decide) this
  · have : 2 ^ 51 * g' = 2 ^ 51 * (-M.g) := by rw [hg']; linear_combination 2 ^ (51 - N) * r2 - M.g * e
    exact Int.eq_of_mul_eq_mul_left (by decide) this

/-- The update's rows are multiples of `2^51`. -/
theorem rows_dvd {d f g : Int} {N : Nat} (hf : f % 2 = 1) (hN : N ≤ 51) :
    (2 ^ (51 - N) * (msteps N (MSt.init d f g)).u * f + 2 ^ (51 - N) * (msteps N (MSt.init d f g)).v * g) =
      -(2 ^ 51 * -(msteps N (MSt.init d f g)).f) ∧
    (2 ^ (51 - N) * (msteps N (MSt.init d f g)).q * f + 2 ^ (51 - N) * (msteps N (MSt.init d f g)).r * g) =
      -(2 ^ 51 * -(msteps N (MSt.init d f g)).g) := by
  obtain ⟨r1, r2⟩ := msteps_mat (d := d) (g := g) hf N
  set M := msteps N (MSt.init d f g)
  have e : (2 : Int) ^ (51 - N) * 2 ^ N = 2 ^ 51 := by rw [← pow_add, Nat.sub_add_cancel hN]
  constructor
  · linear_combination -(2 ^ (51 - N) * r1) + M.f * e
  · linear_combination -(2 ^ (51 - N) * r2) + M.g * e

end VG.Proof.Weierstrass.X86_64.IV
