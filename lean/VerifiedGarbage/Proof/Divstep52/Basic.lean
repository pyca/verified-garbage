/- Ported from crypto-notes (https://github.com/anthropics/crypto-notes, note 2,
`proofs/NistP/Inversion/`: `Divstep.lean`, `DivstepLemmas.lean`, `MatrixDefs.lean`, `Matrix.lean`, `PackedGroup.lean`, `InverseDefs.lean`, `Inverse.lean`), MIT or CC0. -/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import VerifiedGarbage.Proof.Framework.PowLit

@[expose] public section

/-! ## From crypto-notes' `Divstep.lean` -/

/-!
# Divsteps

A *divstep* (Bernstein and Yang, "Fast constant-time gcd computation and modular inversion", 2019)
acts on a counter and two integers `f` (odd) and `g`.  It makes `g` even by adding or subtracting
`f`, halves it, and sometimes exchanges the roles of the two numbers; the counter decides when.
For the rules named below, `g = 0` and `f = ± gcd` after enough steps (`Count*.lean`); this is not so for
every choice of the parameters.

All variants used here are instances of one step with four public parameters (`Kind`); a `Rule` says
which kind step number `k` has.  The counter `y` is always normalised so that it is an integer, starts
at `0`, and an exchange happens when `g` is odd and `0 ≤ y`.

This file imports nothing and everything in it is computable.
-/

namespace VG.Proof.Divstep52

/-- The state of the iteration: the counter `y`, the odd number `f`, and `g`. -/
structure State where
  y : Int
  f : Int
  g : Int
  deriving Repr, DecidableEq

/-- The public parameters of one step.
* `swapAdd`: on an exchange the new `g` is `(g + f)/2` if true, `(g - f)/2` if false;
* `keepAdd`: the same choice when `g` is odd and there is no exchange;
* `inc`: without exchange the counter grows by 1 if true, by 0 if false;
* `off`: on an exchange the counter becomes `-y - 1` if true, `-y` if false. -/
structure Kind where
  swapAdd : Bool
  keepAdd : Bool
  inc : Bool
  off : Bool
  deriving Repr, DecidableEq

/-- `1` for true, `-1` for false. -/
def sign (b : Bool) : Int := if b then 1 else -1

/-- `1` for true, `0` for false. -/
def bit (b : Bool) : Int := if b then 1 else 0

/-- One step.  The divisions are exact when `f` is odd. -/
def step (k : Kind) (s : State) : State :=
  if s.g % 2 = 0 then ⟨s.y + bit k.inc, s.f, s.g / 2⟩
  else if 0 ≤ s.y then ⟨-s.y - bit k.off, s.g, (s.g + sign k.swapAdd * s.f) / 2⟩
  else ⟨s.y + bit k.inc, s.f, (s.g + sign k.keepAdd * s.f) / 2⟩

/-- A rule gives the kind of step number `0, 1, 2, ..`; it does not depend on the data. -/
abbrev Rule := Nat → Kind

/-- The state after `n` steps. -/
def run (r : Rule) (s : State) : Nat → State
  | 0 => s
  | n + 1 => step (r n) (run r s n)

/-- The rule `r` from its step number `m` on. -/
def Rule.drop (r : Rule) (m : Nat) : Rule := fun k => r (m + k)

/-- `m` steps of `r`, then the rule `r'` from its beginning. -/
def Rule.append (r : Rule) (m : Nat) (r' : Rule) : Rule := fun k => if k < m then r k else r' (k - m)

/-- The starting state for modulus `f` and input `g`. -/
def start (f g : Int) : State := ⟨0, f, g⟩

/-! ## The rules -/

/-- The divstep with `δ` starting at `1/2` ("half-delta"; Wuille, Maxwell and O'Connor,
"Bounds on divsteps iterations in safegcd", 2021; see also ePrint 2021/549), with `y = δ - 1/2`:
`(δ, f, g) ↦ (1 - δ, g, (g - f)/2)` if `δ > 0` and `g` is odd, else `(1 + δ, f, (g + (g mod 2) f)/2)`. -/
def halfKind : Kind := ⟨false, true, true, false⟩

/-- All steps are half-delta divsteps. -/
def halfDelta : Rule := fun _ => halfKind

/-! ## The textbook forms, for comparison with the literature -/

/-- The divstep of Bernstein and Yang on `(δ, f, g)` with an integer `δ`. -/
def divstep (δ f g : Int) : Int × Int × Int :=
  if 0 < δ ∧ g % 2 = 1 then (1 - δ, g, (g - f) / 2) else (1 + δ, f, (g + g % 2 * f) / 2)

end VG.Proof.Divstep52

/-! ## From crypto-notes' `DivstepLemmas.lean` -/

/-!
# Invariants of divsteps

For every rule: `f` stays odd, the greatest common divisor is kept, `max(|f|, |g|)` never grows, and
`g = 0` is final.
-/

namespace VG.Proof.Divstep52

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem bit_cases (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

/-- The three cases of a step from an odd `f`, as exact linear relations. -/
theorem step_cases (k : Kind) (s : State) (hf : s.f % 2 = 1) :
    (s.g % 2 = 0 ∧ (step k s).y = s.y + bit k.inc ∧ (step k s).f = s.f ∧ 2 * (step k s).g = s.g) ∨
    (s.g % 2 = 1 ∧ 0 ≤ s.y ∧ (step k s).y = -s.y - bit k.off ∧ (step k s).f = s.g ∧
      2 * (step k s).g = s.g + sign k.swapAdd * s.f) ∨
    (s.g % 2 = 1 ∧ s.y < 0 ∧ (step k s).y = s.y + bit k.inc ∧ (step k s).f = s.f ∧
      2 * (step k s).g = s.g + sign k.keepAdd * s.f) := by
  unfold step
  by_cases hg : s.g % 2 = 0
  · left; simp only [hg, ite_true, true_and]; omega
  · right
    by_cases hy : 0 ≤ s.y
    · left; simp only [hg, hy, ite_true, ite_false, true_and]
      rcases sign_cases k.swapAdd with h | h <;> rw [h] <;> omega
    · right; simp only [hg, hy, ite_false, true_and]
      rcases sign_cases k.keepAdd with h | h <;> rw [h] <;> omega

theorem step_odd (k : Kind) (s : State) (hf : s.f % 2 = 1) : (step k s).f % 2 = 1 := by
  rcases step_cases k s hf with h | h | h <;> omega

/-- STATUS: under every rule `f` stays odd. -/
theorem run_odd (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) : (run r s n).f % 2 = 1 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_odd _ _ ih

theorem run_add (r : Rule) (s : State) (m n : Nat) :
    run r s (m + n) = run (r.drop m) (run r s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => show step _ (run r s (m + n)) = _; rw [ih]; rfl

theorem halfDelta_drop (m : Nat) : halfDelta.drop m = halfDelta := rfl

theorem step_abs_le (k : Kind) (s : State) (hf : s.f % 2 = 1) {B : Int} (h1 : |s.f| ≤ B)
    (h2 : |s.g| ≤ B) : |(step k s).f| ≤ B ∧ |(step k s).g| ≤ B := by
  rw [abs_le] at h1 h2; rw [abs_le, abs_le]
  rcases step_cases k s hf with h | h | h
  · omega
  · rcases sign_cases k.swapAdd with e | e <;> rw [e] at h <;> omega
  · rcases sign_cases k.keepAdd with e | e <;> rw [e] at h <;> omega

/-- STATUS: under every rule a common bound on `|f|` and `|g|` holds after any number of steps. -/
theorem run_abs_le (r : Rule) (s : State) (hf : s.f % 2 = 1) {B : Int} (h1 : |s.f| ≤ B)
    (h2 : |s.g| ≤ B) (n : Nat) : |(run r s n).f| ≤ B ∧ |(run r s n).g| ≤ B := by
  induction n with
  | zero => exact ⟨h1, h2⟩
  | succ n ih => exact step_abs_le _ _ (run_odd r s hf n) ih.1 ih.2

/-- The counter moves by at most one in absolute value. -/
theorem step_y_abs_le (k : Kind) (s : State) : |(step k s).y| ≤ |s.y| + 1 := by
  have := bit_cases k.inc; have := bit_cases k.off
  have := le_abs_self s.y; have := neg_abs_le s.y
  rw [abs_le]; unfold step
  split_ifs <;> simp only <;> omega

/-- STATUS: after `n` steps the counter has grown by at most `n` in absolute value. -/
theorem run_y_abs_le (r : Rule) (s : State) (n : Nat) : |(run r s n).y| ≤ |s.y| + n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have := step_y_abs_le (r n) (run r s n)
    show |(step _ _).y| ≤ _
    push_cast; omega

/-- A step commutes with `(f, g) ↦ (-f, -g)`. -/
theorem step_neg (k : Kind) (y f g : Int) (hf : f % 2 = 1) :
    step k ⟨y, -f, -g⟩ = ⟨(step k ⟨y, f, g⟩).y, -(step k ⟨y, f, g⟩).f, -(step k ⟨y, f, g⟩).g⟩ := by
  have a := step_cases k ⟨y, f, g⟩ hf
  have b := step_cases k ⟨y, -f, -g⟩ (by show -f % 2 = 1; omega)
  generalize step k ⟨y, -f, -g⟩ = u at b
  generalize step k ⟨y, f, g⟩ = v at a
  cases u; simp only [State.mk.injEq, mul_neg] at *
  omega

end VG.Proof.Divstep52

/-! ## From crypto-notes' `MatrixDefs.lean` -/

/-!
# Transition matrices of divsteps (definitions)

A divstep is linear in `(f, g)` once the case is known.  `stepMat` is twice that linear map,
`mat r s n` is `2^n` times the map of `n` steps.  This file needs no library beyond Lean's core and
everything in it is computable.
-/

namespace VG.Proof.Divstep52

/-- The integer matrix with rows `(u, v)` and `(q, r)`. -/
structure Mat where
  u : Int
  v : Int
  q : Int
  r : Int
  deriving Repr, DecidableEq

/-- The unit matrix. -/
def Mat.one : Mat := ⟨1, 0, 0, 1⟩

/-- The product `B * A` (first `A`, then `B`). -/
def Mat.mul (B A : Mat) : Mat :=
  ⟨B.u * A.u + B.v * A.q, B.u * A.v + B.v * A.r, B.q * A.u + B.r * A.q, B.q * A.v + B.r * A.r⟩

/-- The negative. -/
def Mat.neg (T : Mat) : Mat := ⟨-T.u, -T.v, -T.q, -T.r⟩

/-- Twice the linear map of the step of kind `k` taken at `s`. -/
def stepMat (k : Kind) (s : State) : Mat :=
  if s.g % 2 = 0 then ⟨2, 0, 0, 1⟩
  else if 0 ≤ s.y then ⟨0, 2, sign k.swapAdd, 1⟩
  else ⟨2, 0, sign k.keepAdd, 1⟩

/-- `2^n` times the linear map of `n` steps from `s`. -/
def mat (r : Rule) (s : State) : Nat → Mat
  | 0 => .one
  | n + 1 => (stepMat (r n) (run r s n)).mul (mat r s n)

/-- State and matrix after `n` steps in one pass (the efficient form of `run` and `mat`). -/
def runMat (r : Rule) (s : State) : Nat → State × Mat
  | 0 => (s, .one)
  | n + 1 => let p := runMat r s n; (step (r n) p.1, (stepMat (r n) p.1).mul p.2)

/-- The state with both numbers cut to their low `n` bits. -/
def State.low (n : Nat) (s : State) : State := ⟨s.y, s.f % 2 ^ n, s.g % 2 ^ n⟩

end VG.Proof.Divstep52

/-! ## From crypto-notes' `Matrix.lean` -/

/-!
# Transition matrices of divsteps

For every rule: `n` steps are an integer matrix `T` with `2^n (f_n, g_n) = T (f, g)`; each row of
`T` has 1-norm at most `2^n`; `T` and the counter after `n` steps depend only on the low `n` bits
of `f` and `g`; matrices of consecutive inner batches multiply.  These are the facts behind the "jump"
steps of Bernstein and Yang, *Fast constant-time gcd computation and modular inversion*
(TCHES 2019), sections 9 and 10.
-/

namespace VG.Proof.Divstep52

theorem run_succ (r : Rule) (s : State) (n : Nat) : run r s (n + 1) = step (r n) (run r s n) := rfl
@[simp] theorem run_zero (r : Rule) (s : State) : run r s 0 = s := rfl
@[simp] theorem mat_zero (r : Rule) (s : State) : mat r s 0 = .one := rfl
theorem mat_succ (r : Rule) (s : State) (n : Nat) :
    mat r s (n + 1) = (stepMat (r n) (run r s n)).mul (mat r s n) := rfl

/-- The three shapes of a step's matrix. -/
theorem stepMat_cases (k : Kind) (s : State) :
    (s.g % 2 = 0 ∧ stepMat k s = ⟨2, 0, 0, 1⟩) ∨
    (s.g % 2 = 1 ∧ 0 ≤ s.y ∧ stepMat k s = ⟨0, 2, sign k.swapAdd, 1⟩) ∨
    (s.g % 2 = 1 ∧ s.y < 0 ∧ stepMat k s = ⟨2, 0, sign k.keepAdd, 1⟩) := by
  unfold stepMat
  rcases Int.emod_two_eq_zero_or_one s.g with h | h <;> by_cases hy : 0 ≤ s.y <;> simp [h, hy]
  omega

/-- The shapes without their conditions. -/
theorem stepMat_shape (k : Kind) (s : State) :
    stepMat k s = ⟨2, 0, 0, 1⟩ ∨ stepMat k s = ⟨0, 2, 1, 1⟩ ∨ stepMat k s = ⟨0, 2, -1, 1⟩ ∨
    stepMat k s = ⟨2, 0, 1, 1⟩ ∨ stepMat k s = ⟨2, 0, -1, 1⟩ := by
  rcases stepMat_cases k s with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · simp [h]
  · rcases sign_cases k.swapAdd with e | e <;> simp [h, e]
  · rcases sign_cases k.keepAdd with e | e <;> simp [h, e]

/-- One step is its matrix: the division by two is exact. -/
theorem step_mat (k : Kind) (s : State) (h : s.f % 2 = 1) :
    2 * (step k s).f = (stepMat k s).u * s.f + (stepMat k s).v * s.g ∧
    2 * (step k s).g = (stepMat k s).q * s.f + (stepMat k s).r * s.g := by
  rcases step_cases k s h with ⟨a, -, b, c⟩ | ⟨a, a', -, b, c⟩ | ⟨a, a', -, b, c⟩ <;>
    rcases stepMat_cases k s with ⟨d, e⟩ | ⟨d, d', e⟩ | ⟨d, d', e⟩ <;>
    first | omega | (rw [e, b, c]; constructor <;> ring)

/-- STATUS: For every rule and odd `f`, `n` divsteps are the integer matrix
`T = (u v; q r)`: `2^n f_n = u f + v g` and `2^n g_n = q f + r g`. -/
theorem mat_spec (r : Rule) (s : State) (h : s.f % 2 = 1) (n : Nat) :
    2 ^ n * (run r s n).f = (mat r s n).u * s.f + (mat r s n).v * s.g ∧
    2 ^ n * (run r s n).g = (mat r s n).q * s.f + (mat r s n).r * s.g := by
  induction n with
  | zero => simp [Mat.one]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := step_mat (r n) (run r s n) (run_odd r s h n)
    obtain ⟨i1, i2⟩ := ih
    simp only [run_succ, mat_succ, Mat.mul]
    constructor
    · linear_combination (2 ^ n) * h1 + (stepMat (r n) (run r s n)).u * i1
        + (stepMat (r n) (run r s n)).v * i2
    · linear_combination (2 ^ n) * h2 + (stepMat (r n) (run r s n)).q * i1
        + (stepMat (r n) (run r s n)).r * i2

/-- Both rows have 1-norm at most `B`. -/
def Mat.RowsLe (T : Mat) (B : Int) : Prop := |T.u| + |T.v| ≤ B ∧ |T.q| + |T.r| ≤ B

theorem stepMat_rowsLe_mul (k : Kind) (s : State) {T : Mat} {B : Int} (h : T.RowsLe B) :
    ((stepMat k s).mul T).RowsLe (2 * B) := by
  obtain ⟨h1, h2⟩ := h
  rcases stepMat_shape k s with e | e | e | e | e <;> simp only [e, Mat.RowsLe, Mat.mul] <;>
    constructor <;> simp only [Int.abs_eq_natAbs] at * <;> omega

/-- STATUS: Each row of the matrix of `n` steps has `|u| + |v| ≤ 2^n` and `|q| + |r| ≤ 2^n`. -/
theorem mat_rowsLe (r : Rule) (s : State) (n : Nat) : (mat r s n).RowsLe (2 ^ n) := by
  induction n with
  | zero => simp [Mat.RowsLe, Mat.one]
  | succ n ih => rw [pow_succ']; exact stepMat_rowsLe_mul _ _ ih

theorem Mat.mul_assoc (A B D : Mat) : (A.mul B).mul D = A.mul (B.mul D) := by
  simp only [Mat.mul, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

@[simp] theorem Mat.one_mul (A : Mat) : Mat.one.mul A = A := by simp [Mat.mul, Mat.one]
@[simp] theorem Mat.mul_one (A : Mat) : A.mul Mat.one = A := by simp [Mat.mul, Mat.one]

/-- STATUS: The matrix of `m + n` steps is the product of the matrices of the two groups. -/
theorem mat_add (r : Rule) (s : State) (m n : Nat) :
    mat r s (m + n) = (mat (r.drop m) (run r s m) n).mul (mat r s m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, mat_succ, ih, mat_succ, run_add, Mat.mul_assoc]; rfl

/-- Two states with the same counter whose numbers agree modulo `2^k`. -/
def State.Cong (k : Nat) (s t : State) : Prop :=
  s.y = t.y ∧ (2 : Int) ^ k ∣ s.f - t.f ∧ (2 : Int) ^ k ∣ s.g - t.g

theorem State.Cong.mono {j k : Nat} {s t : State} (h : State.Cong k s t) (hj : j ≤ k) :
    State.Cong j s t :=
  ⟨h.1, (pow_dvd_pow 2 hj).trans h.2.1, (pow_dvd_pow 2 hj).trans h.2.2⟩

theorem State.Cong.parity {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) :
    s.f % 2 = t.f % 2 ∧ s.g % 2 = t.g % 2 := by
  obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  rw [pow_succ', mul_assoc] at ha hb; omega

theorem State.Cong.stepMat {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) (c : Kind) :
    stepMat c s = stepMat c t := by
  unfold Divstep52.stepMat; rw [h.parity.2, h.1]

theorem State.Cong.step {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) (c : Kind)
    (ho : s.f % 2 = 1) :
    State.Cong k (step c s) (step c t) ∧ (2 : Int) ^ (k + 1) ∣ (step c s).f - (step c t).f := by
  have h2 := h.stepMat c
  obtain ⟨pf, pg⟩ := h.parity
  obtain ⟨hc, hf, hg⟩ := h
  have hf' : (2 : Int) ^ (k + 1) ∣ (Divstep52.step c s).f - (Divstep52.step c t).f := by
    unfold Divstep52.step; rw [← pg, ← hc]; split_ifs <;> with_reducible assumption
  refine ⟨⟨?_, (pow_dvd_pow 2 (Nat.le_succ k)).trans hf', ?_⟩, hf'⟩
  · unfold Divstep52.step; rw [← pg, ← hc]; split_ifs <;> rfl
  have e1 := (step_mat c s ho).2
  have e2 := (step_mat c t (pf ▸ ho)).2
  rw [← h2] at e2
  have : (2 : Int) ^ (k + 1) ∣ 2 * ((Divstep52.step c s).g - (Divstep52.step c t).g) := by
    have : 2 * ((Divstep52.step c s).g - (Divstep52.step c t).g) =
        (Divstep52.stepMat c s).q * (s.f - t.f) + (Divstep52.stepMat c s).r * (s.g - t.g) := by
      linear_combination e1 - e2
    rw [this]; exact Int.dvd_add (hf.mul_left _) (hg.mul_left _)
  rw [pow_succ'] at this
  exact (mul_dvd_mul_iff_left (by norm_num)).1 this

/-- STATUS: If two starting pairs agree modulo `2^(n+k)` (same counter, `f` odd), then after `n`
steps the matrices and counters are equal and the pairs agree modulo `2^k`: the matrix of `n`
steps depends only on the low `n` bits of `f` and `g`. -/
theorem run_cong (r : Rule) (n k : Nat) {s t : State} (h : State.Cong (n + k) s t)
    (ho : s.f % 2 = 1) : State.Cong k (run r s n) (run r t n) ∧ mat r s n = mat r t n := by
  induction n generalizing k with
  | zero => exact ⟨by simpa using h, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1) (by rwa [show n + (k + 1) = n + 1 + k by ring])
    exact ⟨(h1.step _ (run_odd r s ho n)).1, by rw [mat_succ, mat_succ, h2, h1.stepMat]⟩

theorem State.cong_low (n : Nat) (s : State) : State.Cong n s (s.low n) :=
  ⟨rfl, by simp [State.low, Int.dvd_self_sub_emod], by simp [State.low, Int.dvd_self_sub_emod]⟩

/-- The matrix and the counter after `n` steps can be computed from the low `n` bits. -/
theorem mat_low (r : Rule) (s : State) (ho : s.f % 2 = 1) (n : Nat) :
    mat r (s.low n) n = mat r s n ∧ (run r (s.low n) n).y = (run r s n).y := by
  obtain ⟨h1, h2⟩ := run_cong r n 0 (s.cong_low n) ho
  exact ⟨h2.symm, h1.1.symm⟩

/-- Negating both numbers negates the whole run and keeps counters and matrices. -/
theorem run_mat_neg (r : Rule) (s : State) (ho : s.f % 2 = 1) (n : Nat) :
    run r ⟨s.y, -s.f, -s.g⟩ n = ⟨(run r s n).y, -(run r s n).f, -(run r s n).g⟩ ∧
    mat r ⟨s.y, -s.f, -s.g⟩ n = mat r s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨by rw [run_succ, ih.1, step_neg _ _ _ _ (run_odd r s ho n)]; rfl, ?_⟩
    rw [mat_succ, mat_succ, ih.1, ih.2]
    congr 1
    unfold stepMat
    rw [show -(run r s n).g % 2 = (run r s n).g % 2 by omega]

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedGroup.lean` -/

/-!
# A group of steps on packed words, at the level of integers

A group of `N` steps is steered by the low `N` bits `f0, g0` of `f, g`.  Adding multiples of `2^N` to
`f0` and `g0` changes no decision, and the multiples are carried along linearly.  So the *same* division
steps, run on the two integers `f0` and `g0 + 2^a 2^N`, end in `f' + 2^a v` and `g' + 2^a r`: the low
results and the second column of the matrix share two machine words. (With both columns in the words, as
in Bernstein et al. (EUROCRYPT 2026) and s2n-bignum, this layout has room for 20 steps; with one column for 30,
for 31 with a negative mark (`PackedWide`), or for 27 in the steps that select by `bzhi`.)  The first column is recovered from `u f0 + v g0 = 2^N f'`
and `-1/f0` modulo a power of two, and the low bits of the next group from one number `γ` that is known
before the group ends.
-/

namespace VG.Proof.Divstep52

/-- After `i ≤ N` steps from `(f + a 2^N, g + b 2^N)` the pair is that of `(f, g)` plus
`2^(N-i)` times the matrix applied to `(a, b)`; counter and matrix are those of `(f, g)`. -/
theorem run_add_high (r : Rule) (s : State) (ho : s.f % 2 = 1) (i j : Nat) (a b : Int) :
    run r ⟨s.y, s.f + a * 2 ^ (i + j), s.g + b * 2 ^ (i + j)⟩ i =
      ⟨(run r s i).y, (run r s i).f + 2 ^ j * ((mat r s i).u * a + (mat r s i).v * b),
        (run r s i).g + 2 ^ j * ((mat r s i).q * a + (mat r s i).r * b)⟩ ∧
    mat r ⟨s.y, s.f + a * 2 ^ (i + j), s.g + b * 2 ^ (i + j)⟩ i = mat r s i := by
  set t : State := ⟨s.y, s.f + a * 2 ^ (i + j), s.g + b * 2 ^ (i + j)⟩ with ht
  have hc : State.Cong (i + j) s t := ⟨rfl, by simp [ht], by simp [ht]⟩
  obtain ⟨h1, h2⟩ := run_cong r i j hc ho
  have hto : t.f % 2 = 1 ∨ i = 0 := by
    rcases i with _ | i
    · exact .inr rfl
    · left; rw [← ho]; exact (State.Cong.parity (hc.mono (by omega : 0 + 1 ≤ _))).1.symm
  refine ⟨?_, h2.symm⟩
  rcases hto with hto | rfl
  swap
  · simp [ht, Mat.one, mul_comm]
  obtain ⟨a1, a2⟩ := mat_spec r s ho i
  obtain ⟨b1, b2⟩ := mat_spec r t hto i
  rw [← h2] at b1 b2
  have hp : (2 : Int) ^ i ≠ 0 := by positivity
  have e1 : (run r t i).f = (run r s i).f + 2 ^ j * ((mat r s i).u * a + (mat r s i).v * b) := by
    apply mul_left_cancel₀ hp; simp only [ht] at b1 ⊢; linear_combination b1 - a1
  have e2 : (run r t i).g = (run r s i).g + 2 ^ j * ((mat r s i).q * a + (mat r s i).r * b) := by
    apply mul_left_cancel₀ hp; simp only [ht] at b2 ⊢; linear_combination b2 - a2
  rw [← e1, ← e2, h1.1]

/-- STATUS: The long numbers after a group from the short ones: if `f0` is odd, `f = f0 + 2^N F` and
`g = g0 + 2^N G`, then `N` steps give `f' + u F + v G` and `g' + q F + r G`, where `f', g'` and the
matrix come from `N` steps on `(f0, g0)`. -/
theorem run_split (r : Rule) (s : State) (ho : s.f % 2 = 1) (N : Nat) (a b : Int) :
    run r ⟨s.y, s.f + a * 2 ^ N, s.g + b * 2 ^ N⟩ N =
      ⟨(run r s N).y, (run r s N).f + ((mat r s N).u * a + (mat r s N).v * b),
        (run r s N).g + ((mat r s N).q * a + (mat r s N).r * b)⟩ := by
  simpa using (run_add_high r s ho N 0 a b).1

/-- STATUS: Packed group: for odd `f0`, `N` steps on the integers `(f0, g0 + m 2^N)` end in
`(f' + m v, g' + m r)`, with the counter of the run on `(f0, g0)`. -/
theorem run_packed (r : Rule) (s : State) (ho : s.f % 2 = 1) (N : Nat) (m : Int) :
    run r ⟨s.y, s.f, s.g + m * 2 ^ N⟩ N =
      ⟨(run r s N).y, (run r s N).f + m * (mat r s N).v, (run r s N).g + m * (mat r s N).r⟩ := by
  simpa [mul_comm] using run_split r s ho N 0 m

/-- From `N`-bit numbers the results stay below `2^N` in size. -/
theorem run_low_abs_lt (r : Rule) (s : State) (ho : s.f % 2 = 1) {N : Nat} (hN : 0 < N) (i : Nat) :
    |(run r (s.low N) i).f| < 2 ^ N ∧ |(run r (s.low N) i).g| < 2 ^ N := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have ho' : (s.low N).f % 2 = 1 := by
    rw [← ho]; exact (State.Cong.parity ((s.cong_low N).mono (by omega : 0 + 1 ≤ _))).1.symm
  have := run_abs_le r (s.low N) ho' (B := 2 ^ N - 1)
    (by have := Int.emod_nonneg s.f hp.ne'; have := Int.emod_lt_of_pos s.f hp
        rw [abs_le]; simp only [State.low]; omega)
    (by have := Int.emod_nonneg s.g hp.ne'; have := Int.emod_lt_of_pos s.g hp
        rw [abs_le]; simp only [State.low]; omega) i
  omega

/-- The upper field of a packed number: add half the field's unit and shift. -/
theorem field_high {x v P h : Int} (h1 : 0 ≤ x + h) (h2 : x + h < P) :
    (x + P * v + h) / P = v := by
  have hP : 0 < P := by omega
  rw [show x + P * v + h = (x + h) + P * v by ring, Int.add_mul_ediv_left _ _ hP.ne',
    Int.ediv_eq_zero_of_lt h1 h2, zero_add]

end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseDefs.lean` -/

/-!
# Modular inversion by blocks of divsteps (definitions)

Beside `f` and `g` run two cofactors `d` and `e` with `d x = c f` and `e x = c g` modulo `M`, for a
public constant `c`.  A block computes the matrix of `N` steps from the low `N` bits of `f` and `g`
and applies it to the four long numbers.  For `f, g` the division by `2^N` is exact; for `d, e` a
multiple of `M` is added first that makes a division by `2^k` exact (Montgomery's trick).

This file needs no library beyond Lean's core and everything in it is computable.
-/

namespace VG.Proof.Divstep52

/-- `(a + t M) / 2^k` with `t = a w mod 2^k`; the division is exact if `w = -1/M` modulo `2^k`. -/
def montDiv (M w : Int) (k : Nat) (a : Int) : Int := (a + a * w % 2 ^ k * M) / 2 ^ k

/-- Counter and long numbers. -/
structure Long where
  y : Int
  f : Int
  g : Int
  d : Int
  e : Int
  deriving Repr, DecidableEq

/-- The divstep state inside. -/
def Long.state (s : Long) : State := ⟨s.y, s.f, s.g⟩

/-- One block: `N` steps of the rule on the low bits, then the update of the long numbers. -/
def block (r : Rule) (M w : Int) (N k : Nat) (s : Long) : Long :=
  let p := runMat r (s.state.low N) N
  let T := p.2
  ⟨p.1.y, (T.u * s.f + T.v * s.g) / 2 ^ N, (T.q * s.f + T.r * s.g) / 2 ^ N,
    montDiv M w k (T.u * s.d + T.v * s.e), montDiv M w k (T.q * s.d + T.r * s.e)⟩

/-- `b` blocks. -/
def blocks (r : Rule) (M w : Int) (N k : Nat) (s : Long) : Nat → Long
  | 0 => s
  | b + 1 => block (r.drop (N * b)) M w N k (blocks r M w N k s b)

end VG.Proof.Divstep52

/-! ## From crypto-notes' `Inverse.lean` -/

/-!
# Modular inversion by blocks of divsteps

The invariant `d x = c f`, `e x = c g` modulo `M` (`Tracks`) under any update that is exact up to a
multiple of `M` and a power of two; sizes of `d` and `e` for the usual forms of the update; the
final sign and reduction; and the whole algorithm.  An earlier machine-checked treatment of this
algorithm is Hvass, Aranha and Spitters, *High-assurance field inversion for curve-based
cryptography* (ePrint 2021/549).
-/

namespace VG.Proof.Divstep52

/-- `d x = c f` modulo `M`. -/
def Tracks (M x c f d : Int) : Prop := M ∣ d * x - c * f

theorem odd_dvd_of_dvd_pow_mul {M a : Int} (hM : M % 2 = 1) (k : Nat) (h : M ∣ 2 ^ k * a) :
    M ∣ a := by
  have : IsCoprime M 2 := ⟨1, -(M / 2), by omega⟩
  exact (this.pow_right (n := k)).dvd_of_dvd_mul_left h

/-- STATUS: The invariant under one row of an update, in its most general form: if
`2^N f' = u f + v g`, `2^k d' = a (u d + v e)` and `2^k c' = a 2^N c` modulo an odd `M`, then
`d x = c f` and `e x = c g` give `d' x = c' f'`.  It covers every choice of the multiple of `M`,
division by more or fewer bits than `N` or by none, scaled or negated matrices, and a unit matrix
applied in a first pass. -/
theorem Tracks.update {M x c f g d e u v a c' f' d' : Int} {N k : Nat} (hM : M % 2 = 1)
    (hd : Tracks M x c f d) (he : Tracks M x c g e) (hf : 2 ^ N * f' = u * f + v * g)
    (hd' : M ∣ 2 ^ k * d' - a * (u * d + v * e)) (hc : M ∣ 2 ^ k * c' - a * 2 ^ N * c) :
    Tracks M x c' f' d' := by
  apply odd_dvd_of_dvd_pow_mul hM k
  have := (((hd'.mul_left x).add (hd.mul_left (a * u))).add (he.mul_left (a * v))).sub
    (hc.mul_left f')
  convert this using 1
  linear_combination (-a * c) * hf

/-! ## Montgomery division -/

theorem abs_row_le {u v d e P B : Int} (h : |u| + |v| ≤ P) (hd : |d| ≤ B) (he : |e| ≤ B) :
    |u * d + v * e| ≤ P * B := by
  have := abs_add_le (u * d) (v * e)
  rw [abs_mul, abs_mul] at this
  nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg d]

/-- STATUS: Size of an update: if `|u| + |v| ≤ 2^N`, `|d|, |e| ≤ B`, and `2^(N+j) d'` is
`u d + v e` plus a multiple `t M` with `|t| ≤ 2^(N+j)`, then `|d'| ≤ B / 2^j + M`. For `j = 0` the
bound grows by `M` in each block; for `j > 0` a bound with `B + 2^j M ≤ 2^j B` is kept. -/
theorem update_size {M u v d e t d' B : Int} {N j : Nat} (hM : 0 ≤ M) (h : |u| + |v| ≤ 2 ^ N)
    (hd : |d| ≤ B) (he : |e| ≤ B) (ht : |t| ≤ 2 ^ (N + j))
    (hd' : 2 ^ (N + j) * d' = u * d + v * e + t * M) : 2 ^ j * |d'| ≤ B + 2 ^ j * M := by
  have h1 := abs_row_le h hd he
  have h2 : |t * M| ≤ 2 ^ (N + j) * M := by
    rw [abs_mul, abs_of_nonneg hM]; exact mul_le_mul_of_nonneg_right ht hM
  have h3 : 2 ^ (N + j) * |d'| ≤ 2 ^ N * B + 2 ^ (N + j) * M := by
    have := abs_add_le (u * d + v * e) (t * M)
    rw [← hd', abs_mul, abs_of_pos (by positivity : (0 : Int) < 2 ^ (N + j))] at this
    omega
  have hp : (0 : Int) < 2 ^ N := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [pow_add] at h3; linarith

end VG.Proof.Divstep52
