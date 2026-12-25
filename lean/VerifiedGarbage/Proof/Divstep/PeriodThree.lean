module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Divsteps with public parameters

Divsteps (Bernstein and Yang, "Fast constant-time gcd computation and modular inversion", 2019) on a
counter `y` and two integers `f` (odd) and `g`, each step of one of several kinds, which a public `Rule`
gives by the step number. The counter starts at 0 and a step exchanges `f` and `g` when `g` is odd and
`0 ≤ y`. `periodThree` takes the sign of `f` in `(g ± f)/2` from the step number, `-, -, +`, and leaves
out the counter's increment at every third step.

Ported from crypto-notes' note 000002 (`proofs/NistP/Inversion/Divstep.lean` and
`DivstepLemmas.lean`, CC0), proved here, with how many steps the rule needs (below).
For every rule `f` stays odd and the greatest common divisor of `f` and `g` is kept.
-/

set_option compiler.extract_closed false

@[expose] public section

namespace VG.Proof.Divstep.Periodic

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

/-- The starting state for modulus `f` and input `g`. -/
def start (f g : Int) : State := ⟨0, f, g⟩

/-- A step whose sign is public: `g` odd always becomes `(g ± f)/2` with the given sign, exchange or not. -/
def publicKind (add inc : Bool) : Kind := ⟨add, add, inc, false⟩

/-- The rule of period three with public signs `-, -, +` and increments `0, 1, 1`.  It needs about 15%
more steps than the half-delta rule, but a step has fewer instructions and a shorter dependency chain. -/
def periodThree : Rule := fun k =>
  match k % 3 with
  | 0 => publicKind false false
  | 1 => publicKind false true
  | _ => publicKind true true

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

/-- under every rule `f` stays odd. -/
theorem run_odd (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) : (run r s n).f % 2 = 1 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_odd _ _ ih

private theorem gcd_half (f g : Int) (hf : f % 2 = 1) : Int.gcd f (2 * g) = Int.gcd f g := by
  have h2 : Int.gcd f 2 = 1 := by
    have : f = 1 + 2 * (f / 2) := by omega
    rw [this, Int.gcd_comm, Int.gcd_add_mul_left_right]; rfl
  have h2' : Nat.Coprime 2 f.natAbs := by
    rw [Nat.coprime_comm]; exact h2
  unfold Int.gcd
  rw [Int.natAbs_mul]
  exact Nat.Coprime.gcd_mul_left_cancel_right _ h2'

theorem step_gcd (k : Kind) (s : State) (hf : s.f % 2 = 1) :
    Int.gcd (step k s).f (step k s).g = Int.gcd s.f s.g := by
  rw [← gcd_half _ _ (step_odd k s hf)]
  rcases step_cases k s hf with ⟨_, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ <;> rw [h1, h2]
  · rw [Int.gcd_comm s.f]
    rcases sign_cases k.swapAdd with h | h <;> rw [h]
    · simp
    · rw [show s.g + -1 * s.f = s.g - s.f by ring]; simp
  · simp

/-- under every rule the greatest common divisor of `f` and `g` is kept. -/
theorem run_gcd (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) :
    Int.gcd (run r s n).f (run r s n).g = Int.gcd s.f s.g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih]; exact step_gcd _ _ (run_odd r s hf n)

theorem step_of_g_zero (k : Kind) (s : State) (hg : s.g = 0) :
    (step k s).g = 0 ∧ (step k s).f = s.f := by
  simp [step, hg]

/-- once `g = 0`, further steps leave `f` and `g` unchanged. -/
theorem run_of_g_zero (r : Rule) (s : State) {m n : Nat} (hmn : m ≤ n) (hg : (run r s m).g = 0) :
    (run r s n).g = 0 ∧ (run r s n).f = (run r s m).f := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨hg, rfl⟩
  | succ n _ ih =>
    have := step_of_g_zero (r n) (run r s n) ih.1
    exact ⟨this.1, this.2.trans ih.2⟩

/-- When `g = 0`, `|f|` is the greatest common divisor of the inputs. -/
theorem natAbs_f_of_g_zero (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat)
    (hg : (run r s n).g = 0) : (run r s n).f.natAbs = Int.gcd s.f s.g := by
  rw [← run_gcd r s hf n, hg, Int.gcd_zero_right]

theorem run_add (r : Rule) (s : State) (m n : Nat) :
    run r s (m + n) = run (r.drop m) (run r s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => show step _ (run r s (m + n)) = _; rw [ih]; rfl

/-- A step commutes with `(f, g) ↦ (-f, -g)`. -/
theorem step_neg (k : Kind) (y f g : Int) (hf : f % 2 = 1) :
    step k ⟨y, -f, -g⟩ = ⟨(step k ⟨y, f, g⟩).y, -(step k ⟨y, f, g⟩).f, -(step k ⟨y, f, g⟩).g⟩ := by
  have a := step_cases k ⟨y, f, g⟩ hf
  have b := step_cases k ⟨y, -f, -g⟩ (by show -f % 2 = 1; omega)
  generalize step k ⟨y, -f, -g⟩ = u at b
  generalize step k ⟨y, f, g⟩ = v at a
  cases u; simp only [State.mk.injEq, mul_neg] at *
  omega

/-!
## Transition matrices of divsteps with public parameters

For every rule: `n` steps are an integer matrix `T` with `2^n (f_n, g_n) = T (f, g)`; each row of
`T` has 1-norm at most `2^n`; `T` and the counter after `n` steps depend only on the low `n` bits
of `f` and `g`; matrices of consecutive inner batches multiply.  These are the facts behind the "jump"
steps of Bernstein and Yang, *Fast constant-time gcd computation and modular inversion*
(TCHES 2019), sections 9 and 10.

Ported from crypto-notes' note 000002 (`proofs/NistP/Inversion/MatrixDefs.lean` and
`Matrix.lean`, CC0).
-/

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

/-- The determinant. -/
def Mat.det (T : Mat) : Int := T.u * T.r - T.v * T.q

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

/-- For every rule and odd `f`, `n` divsteps are the integer matrix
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

/-- Each row of the matrix of `n` steps has `|u| + |v| ≤ 2^n` and `|q| + |r| ≤ 2^n`. -/
theorem mat_rowsLe (r : Rule) (s : State) (n : Nat) : (mat r s n).RowsLe (2 ^ n) := by
  induction n with
  | zero => simp [Mat.RowsLe, Mat.one]
  | succ n ih => rw [pow_succ']; exact stepMat_rowsLe_mul _ _ ih

theorem Mat.det_mul (B A : Mat) : (B.mul A).det = B.det * A.det := by
  simp only [Mat.det, Mat.mul]; ring

theorem stepMat_abs_det (k : Kind) (s : State) : |(stepMat k s).det| = 2 := by
  rcases stepMat_shape k s with e | e | e | e | e <;> simp [e, Mat.det]

/-- The determinant of the matrix of `n` steps is `±2^n`. -/
theorem mat_abs_det (r : Rule) (s : State) (n : Nat) : |(mat r s n).det| = 2 ^ n := by
  induction n with
  | zero => simp [Mat.det, Mat.one]
  | succ n ih => rw [mat_succ, Mat.det_mul, abs_mul, ih, stepMat_abs_det, pow_succ']

/-- After at least one step the first row is even. -/
theorem mat_row_even (r : Rule) (s : State) (n : Nat) :
    2 ∣ (mat r s (n + 1)).u ∧ 2 ∣ (mat r s (n + 1)).v := by
  rw [mat_succ]
  rcases stepMat_shape (r n) (run r s n) with e | e | e | e | e <;> simp [e, Mat.mul]

/-- After at least one step the entries of the second row are *strictly* below `2^n` in size
(packed words need this: the field that holds `r` has no room for both `2^n` and `-2^n`). -/
theorem mat_abs_qr_lt (r : Rule) (s : State) (n : Nat) :
    |(mat r s (n + 1)).q| < 2 ^ (n + 1) ∧ |(mat r s (n + 1)).r| < 2 ^ (n + 1) := by
  obtain ⟨-, h⟩ := mat_rowsLe r s (n + 1)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mat_row_even r s n
  have hd := mat_abs_det r s (n + 1)
  have hp : (0 : Int) < 2 ^ (n + 1) := by positivity
  set T := mat r s (n + 1)
  set P : Int := 2 ^ (n + 1)
  have hq := abs_nonneg T.q; have hr := abs_nonneg T.r
  constructor <;> by_contra hc
  · have h0 : T.r = 0 := abs_eq_zero.1 (by omega)
    have h1 : |T.q| = P := by omega
    rw [Mat.det, h0, hb, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, h1] at hd
    have : 2 * |b| = 1 := mul_right_cancel₀ hp.ne' (by simpa using hd)
    omega
  · have h0 : T.q = 0 := abs_eq_zero.1 (by omega)
    have h1 : |T.r| = P := by omega
    rw [Mat.det, h0, ha, mul_zero, sub_zero, abs_mul, abs_mul, h1] at hd
    have : 2 * |a| = 1 := mul_right_cancel₀ hp.ne' (by simpa using hd)
    omega

/-- No entry is `-2^n`: all four lie in `(-2^n, 2^n]`, so those of the negated matrix lie in
`[-2^n, 2^n)`, which is the range of a signed number of `n + 1` bits. -/
theorem mat_entries_gt (r : Rule) (s : State) (n : Nat) :
    -2 ^ n < (mat r s n).u ∧ -2 ^ n < (mat r s n).v ∧ -2 ^ n < (mat r s n).q ∧
    -2 ^ n < (mat r s n).r := by
  induction n with
  | zero => simp [Mat.one]
  | succ n ih =>
    have h := mat_abs_qr_lt r s n
    rw [abs_lt, abs_lt] at h
    refine ⟨?_, ?_, h.1.1, h.2.1⟩ <;> rw [mat_succ, pow_succ] <;>
    rcases stepMat_shape (r n) (run r s n) with e | e | e | e | e <;>
      simp only [e, Mat.mul] <;> omega

/-- From `g = 0` every step is a halving. -/
theorem mat_of_g_zero (r : Rule) (s : State) (h : s.g = 0) (n : Nat) :
    mat r s n = ⟨2 ^ n, 0, 0, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (run_of_g_zero r s (Nat.zero_le n) h).1
    rw [mat_succ, ih]; simp [stepMat, this, Mat.mul, pow_succ']

theorem Mat.mul_assoc (A B D : Mat) : (A.mul B).mul D = A.mul (B.mul D) := by
  simp only [Mat.mul, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

@[simp] theorem Mat.one_mul (A : Mat) : Mat.one.mul A = A := by simp [Mat.mul, Mat.one]
@[simp] theorem Mat.mul_one (A : Mat) : A.mul Mat.one = A := by simp [Mat.mul, Mat.one]

/-- The matrix of `m + n` steps is the product of the matrices of the two groups. -/
theorem mat_add (r : Rule) (s : State) (m n : Nat) :
    mat r s (m + n) = (mat (r.drop m) (run r s m) n).mul (mat r s m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, mat_succ, ih, mat_succ, run_add, Mat.mul_assoc]; rfl

/-- The one-pass form computes the state and the matrix. -/
theorem runMat_eq (r : Rule) (s : State) (n : Nat) : runMat r s n = (run r s n, mat r s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runMat, ih]; rfl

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
  unfold Periodic.stepMat; rw [h.parity.2, h.1]

theorem State.Cong.step {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) (c : Kind)
    (ho : s.f % 2 = 1) :
    State.Cong k (step c s) (step c t) ∧ (2 : Int) ^ (k + 1) ∣ (step c s).f - (step c t).f := by
  have h2 := h.stepMat c
  obtain ⟨pf, pg⟩ := h.parity
  obtain ⟨hc, hf, hg⟩ := h
  have hf' : (2 : Int) ^ (k + 1) ∣ (Periodic.step c s).f - (Periodic.step c t).f := by
    unfold Periodic.step; rw [← pg, ← hc]; split_ifs <;> with_reducible assumption
  refine ⟨⟨?_, (pow_dvd_pow 2 (Nat.le_succ k)).trans hf', ?_⟩, hf'⟩
  · unfold Periodic.step; rw [← pg, ← hc]; split_ifs <;> rfl
  have e1 := (step_mat c s ho).2
  have e2 := (step_mat c t (pf ▸ ho)).2
  rw [← h2] at e2
  have : (2 : Int) ^ (k + 1) ∣ 2 * ((Periodic.step c s).g - (Periodic.step c t).g) := by
    have : 2 * ((Periodic.step c s).g - (Periodic.step c t).g) =
        (Periodic.stepMat c s).q * (s.f - t.f) + (Periodic.stepMat c s).r * (s.g - t.g) := by
      linear_combination e1 - e2
    rw [this]; exact Int.dvd_add (Int.dvd_trans hf (Int.dvd_mul_left _ _)) (Int.dvd_trans hg (Int.dvd_mul_left _ _))
  rw [pow_succ'] at this
  exact (mul_dvd_mul_iff_left (by norm_num)).1 this

/-- If two starting pairs agree modulo `2^(n+k)` (same counter, `f` odd), then after `n`
steps the matrices and counters are equal and the pairs agree modulo `2^k`: the matrix of `n`
steps depends only on the low `n` bits of `f` and `g`. -/
theorem run_cong (r : Rule) (n k : Nat) {s t : State} (h : State.Cong (n + k) s t)
    (ho : s.f % 2 = 1) : State.Cong k (run r s n) (run r t n) ∧ mat r s n = mat r t n := by
  induction n generalizing k with
  | zero => exact ⟨by simpa using h, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1) (by rwa [show n + (k + 1) = n + 1 + k by ring])
    exact ⟨(h1.step _ (run_odd r s ho n)).1, by rw [mat_succ, mat_succ, h2, h1.stepMat]⟩

/-- After at least one step, `f` is right to one more bit than `g`. -/
theorem run_cong_f (r : Rule) (n k : Nat) {s t : State} (h : State.Cong (n + 1 + k) s t)
    (ho : s.f % 2 = 1) : (2 : Int) ^ (k + 1) ∣ (run r s (n + 1)).f - (run r t (n + 1)).f :=
  (((run_cong r n (k + 1) (by rwa [show n + (k + 1) = n + 1 + k by ring]) ho).1).step _
    (run_odd r s ho n)).2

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

-- A small instance: six half-delta steps from `(f, g) = (11, 7)`.

/-!
## A checker for step-count certificates

A step is one of three linear maps of `(f, g)`, chosen by the sign of the counter and the parity of `g`.
Forget the parity: a family of sets `K(c, y) ⊆ ℝ²`, one for each phase `c` of a periodic rule and each
counter value `y`, is *invariant at rate `L`* if `L` times each map allowed at `(c, y)` takes `K(c, y)`
into the set of the next phase and counter.  Then `L^n (f, g) / M ∈ K` after `n` steps from a start in
`M K(0, 0)`, and as soon as `L^n / M` is large enough no integer point with `f ≠ 0`, `g ≠ 0` is left.
(Convex hulls over all branches are the method of Wuille, Maxwell and O'Connor, "Bounds on divsteps
iterations in safegcd", 2021, as described in ePrint 2021/549; that work computes the hulls for one
input size at a time.  Invariant families are the "stable hulls" of Bernstein, Chen, Harrison, Huang,
Maxwell, Wang, Wuille and Yang, "Accelerating and verifying constant-time modular inversion",
EUROCRYPT 2026, section 4, checked in HOL Light for the half-delta rule.)

Here each set is an intersection of symmetric slabs `|a x + b z| ≤ c`.  That a slab follows from a list
of slabs is shown by two neighbours of the list (`pairImplies`), so the checker never needs convexity,
vertices or the order of the list: a badly ordered list only makes it refuse.  For `|y| > D` the sets are
boxes that grow and shrink geometrically.

Ported from crypto-notes' note 000002 (`proofs/NistP/Inversion/Hull.lean`, `HullSound.lean` and the
generic part of `Count.lean`, CC0), with the soundness proof over `ℚ` rather than `ℝ`.
-/

/-- The set `|a x + b z| ≤ c`. -/
structure Slab where
  a : Int
  b : Int
  c : Nat

/-- An intersection of slabs. -/
abbrev Poly := List Slab

def Slab.cross (s t : Slab) : Nat := (Int.sub (Int.mul s.a t.b) (Int.mul s.b t.a)).natAbs

/-- The slab `w` contains the intersection of `s` and `t`: write the normal of `w` in those of `s`, `t`. -/
def pairImplies (s t w : Slab) : Bool :=
  Nat.ble (Nat.add (Nat.mul (w.cross t) s.c) (Nat.mul (s.cross w) t.c)) (Nat.mul (s.cross t) w.c)
    && Nat.blt 0 (s.cross t)

/-- Try the consecutive pairs of `s :: ts` and at last the pair (last, `first`). -/
def anyPair (w first : Slab) : Slab → List Slab → Bool
  | s, [] => pairImplies s first w
  | s, t :: ts => pairImplies s t w || anyPair w first t ts

/-- `P ⊆ w`, shown by two neighbours in `P`. -/
def Poly.implies : Poly → Slab → Bool
  | [], _ => false
  | s :: ts, w => anyPair w s s ts

/-- The map `(x, z) ↦ (A / B) · (p x + q z, r x + s z)` takes `P` into `Q`. -/
def Poly.maps (P : Poly) (A B : Nat) (p q r s : Int) (Q : Poly) : Bool :=
  Q.all fun w => P.implies ⟨A * (w.a * p + w.b * r), A * (w.a * q + w.b * s), B * w.c⟩

/-- No point of `P` has `d |x| ≥ u` and `d |z| ≥ v`. -/
def Poly.excludes (P : Poly) (u v d : Nat) : Bool :=
  (P.any (fun s => decide (0 ≤ s.a * s.b) && Nat.blt (s.c * d) (s.a.natAbs * u + s.b.natAbs * v)) &&
   P.any (fun s => decide (s.a * s.b ≤ 0) && Nat.blt (s.c * d) (s.a.natAbs * u + s.b.natAbs * v)))
  || (Nat.blt 0 u && P.implies ⟨d, 0, u - 1⟩) || (Nat.blt 0 v && P.implies ⟨0, d, v - 1⟩)

/-- The sets of one phase: `polys` for `y = -D, .., D`; `fp`, `gp` bound `T |x|`, `T |z|` at `y = D + 1`, and
`fm`, `gm` at `y = -D - 1`. -/
structure Phase where
  kind : Kind
  polys : List Poly
  fp : Nat
  gp : Nat
  fm : Nat
  gm : Nat

instance : Inhabited Phase := ⟨⟨publicKind false true, [], 0, 0, 0, 0⟩⟩

/-- A certificate: the rate `L = A / B`, the range `D`, the ratios `α = up / E ≥ 1 ≥ β = down / E` and the
unit `1 / T` of the boxes, and the phases. -/
structure Cert where
  A : Nat
  B : Nat
  D : Nat
  T : Nat
  E : Nat
  up : Nat
  down : Nat
  phases : List Phase

namespace Cert
variable (C : Cert)

/-- The phase of step number `k`. -/
def phase (k : Nat) : Phase := C.phases.getD (k % C.phases.length) default

/-- The box `T |x| ≤ F (i / E)^m`, `T |z| ≤ G (j / E)^m`. -/
def box (F i G j m : Nat) : Poly :=
  [⟨(C.T * C.E ^ m : Nat), 0, F * i ^ m⟩, ⟨0, (C.T * C.E ^ m : Nat), G * j ^ m⟩]

/-- The set `K(p, y)`. -/
def polyAt (p : Phase) (y : Int) : Poly :=
  if (C.D : Int) < y then C.box p.fp C.up p.gp C.down (y - C.D - 1).toNat
  else if y < -(C.D : Int) then C.box p.fm C.down p.gm C.up (-y - C.D - 1).toNat
  else p.polys.getD (y + C.D).toNat []

/-- All maps allowed at counter `y` in phase `p` lead into the sets of the next phase `p'`. -/
def checkState (p p' : Phase) (y : Int) : Bool :=
  (C.polyAt p y).maps C.A (2 * C.B) 2 0 0 1 (C.polyAt p' (y + bit p.kind.inc)) &&
  if 0 ≤ y then
    (C.polyAt p y).maps C.A (2 * C.B) 0 2 (sign p.kind.swapAdd) 1 (C.polyAt p' (-y - bit p.kind.off))
  else
    (C.polyAt p y).maps C.A (2 * C.B) 2 0 (sign p.kind.keepAdd) 1 (C.polyAt p' (y + bit p.kind.inc))

/-- `x` if the flag is set, else `E`: the numerator of `(x / E)^flag`. -/
def pick (b : Bool) (x : Nat) : Nat := if b then x else C.E

/-- The maps between boxes, for all boxes at once. -/
def checkTails (p p' : Phase) : Bool :=
  decide (C.A * p.fp * C.E ≤ C.B * p'.fp * C.pick p.kind.inc C.up) &&
  decide (C.A * p.gp * C.E ≤ 2 * C.B * p'.gp * C.pick p.kind.inc C.down) &&
  decide (C.A * p.gp * C.E ≤ C.B * p'.fm * C.pick p.kind.off C.down) &&
  decide (C.A * (p.fp + p.gp) * C.E ≤ 2 * C.B * p'.gm * C.pick p.kind.off C.up) &&
  decide (C.A * p.fm * C.pick p.kind.inc C.down ≤ C.B * p'.fm * C.E) &&
  decide (C.A * (p.fm + p.gm) * C.pick p.kind.inc C.up ≤ 2 * C.B * p'.gm * C.E)

def checkPhase (k : Nat) : Bool :=
  C.checkTails (C.phase k) (C.phase (k + 1)) &&
  (List.range (2 * C.D + 2)).all fun i => C.checkState (C.phase k) (C.phase (k + 1)) (i - C.D - 1)

def checkNumbers : Bool :=
  decide (0 < C.B) && decide (0 < C.T) && decide (0 < C.down) && decide (C.down ≤ C.E) &&
  decide (C.E ≤ C.up) && decide (0 < C.phases.length)

/-- The family of sets is invariant at rate `A / B`. -/
def check : Bool := C.checkNumbers && (List.range C.phases.length).all C.checkPhase

/-- The points `(d, lo) / e` and `(d, hi) / e` lie in `K(0, 0)`. -/
def checkStart (lo hi : Int) (d e : Nat) : Bool :=
  (C.polyAt (C.phase 0) 0).all fun s =>
    decide ((s.a * d + s.b * lo).natAbs ≤ s.c * e) && decide ((s.a * d + s.b * hi).natAbs ≤ s.c * e)

/-- A binary search (not trusted) for the first `m < 2^k` with `x (down / E)^m < y`. -/
def firstBelow (x y : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m =>
    bif Nat.blt (x * C.down ^ (m + 2 ^ k - 1)) (y * C.E ^ (m + 2 ^ k - 1)) then firstBelow x y k m
    else firstBelow x y k (m + 2 ^ k)

/-- No box `T |shrinking| ≤ S β^m`, `T |growing| ≤ G α^m` has a point with `d |shrinking| ≥ s` and
`d |growing| ≥ g`: from `m₀` on the first fails, before `m₀` the second. -/
def tailExcludes (S G s g d m₀ : Nat) : Bool :=
  decide (S * C.down ^ m₀ * d < s * C.T * C.E ^ m₀) &&
  (m₀ == 0 || decide (G * C.up ^ (m₀ - 1) * d < g * C.T * C.E ^ (m₀ - 1)))

/-- No set of the phase `p` has a point with `d |x| ≥ u` and `d |z| ≥ v`. -/
def excludes (p : Phase) (u v d : Nat) : Bool :=
  C.tailExcludes p.gp p.fp v u d (C.firstBelow (p.gp * d) (v * C.T) 11 0) &&
  C.tailExcludes p.fm p.gm u v d (C.firstBelow (p.fm * d) (u * C.T) 11 0) &&
  (List.range (2 * C.D + 1)).all fun i => (p.polys.getD i []).excludes u v d

/-- After `n` steps from a start of size `M`, no state has `|f| ≥ q` and `|g| ≥ q'`. -/
def final (n M q q' : Nat) : Bool :=
  C.excludes (C.phase n) (q * C.A ^ n) (q' * C.A ^ n) (C.B ^ n * M)

end Cert

/-! ## Soundness -/

/-- The point `(x, z)` lies in the slab. -/
def Slab.Mem (s : Slab) (x z : ℚ) : Prop := |(s.a : ℚ) * x + s.b * z| ≤ s.c

/-- The point `(x, z)` lies in every slab of the list. -/
def Poly.Mem (P : Poly) (x z : ℚ) : Prop := ∀ s ∈ P, s.Mem x z

private theorem cast_natAbs (i : Int) : ((i.natAbs : ℕ) : ℚ) = |(i : ℚ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem Slab.cross_cast (s t : Slab) : (s.cross t : ℚ) = |(s.a : ℚ) * t.b - s.b * t.a| := by
  unfold Slab.cross
  rw [cast_natAbs]
  show |((s.a * t.b - s.b * t.a : Int) : ℚ)| = _
  push_cast; rfl

theorem pairImplies_sound {s t w : Slab} (h : pairImplies s t w = true) {x z : ℚ}
    (hs : s.Mem x z) (ht : t.Mem x z) : w.Mem x z := by
  simp only [pairImplies, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (w.cross t : ℚ) * s.c + (s.cross w : ℚ) * t.c ≤ (s.cross t : ℚ) * w.c := by
    exact_mod_cast h1
  have h2' : (0 : ℚ) < (s.cross t : ℚ) := by exact_mod_cast h2
  simp only [Slab.cross_cast] at h1' h2'
  unfold Slab.Mem at *
  refine le_of_mul_le_mul_left (le_trans ?_ h1') h2'
  rw [← abs_mul]
  have : ((s.a : ℚ) * t.b - s.b * t.a) * (w.a * x + w.b * z) =
      (w.a * t.b - w.b * t.a) * (s.a * x + s.b * z) + (s.a * w.b - s.b * w.a) * (t.a * x + t.b * z) := by
    ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

theorem anyPair_sound {w first : Slab} {x z : ℚ} (hf : first.Mem x z) :
    ∀ (ts : List Slab) (s : Slab), anyPair w first s ts = true → s.Mem x z → Poly.Mem ts x z → w.Mem x z
  | [], _, h, hs, _ => pairImplies_sound h hs hf
  | t :: ts, s, h, hs, hts => by
    simp only [anyPair, Bool.or_eq_true] at h
    have ht : t.Mem x z := hts t (by simp)
    rcases h with h | h
    · exact pairImplies_sound h hs ht
    · exact anyPair_sound hf ts t h ht fun u hu => hts u (by simp [hu])

theorem Poly.implies_sound {P : Poly} {w : Slab} (h : P.implies w = true) {x z : ℚ} (hP : P.Mem x z) :
    w.Mem x z := by
  cases P with
  | nil => simp [Poly.implies] at h
  | cons s ts =>
    have hs := hP s (by simp)
    exact anyPair_sound hs ts s h hs fun u hu => hP u (by simp [hu])

theorem Poly.maps_sound {P Q : Poly} {A B : Nat} {p q r s : Int} (h : P.maps A B p q r s Q = true)
    (hB : 0 < B) {x z : ℚ} (hP : P.Mem x z) :
    Q.Mem ((A : ℚ) / B * (p * x + q * z)) ((A : ℚ) / B * (r * x + s * z)) := by
  intro w hw
  have := Poly.implies_sound (List.all_eq_true.1 h w hw) hP
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  unfold Slab.Mem at *
  push_cast at this
  have e : (w.a : ℚ) * (A / B * (p * x + q * z)) + w.b * (A / B * (r * x + s * z)) =
      (A * (w.a * p + w.b * r) * x + A * (w.a * q + w.b * s) * z) / B := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hB', div_le_iff₀ hB']
  linarith

private theorem abs_same {a b x z : ℚ} (h : 0 ≤ a * b) (h' : 0 ≤ x * z) :
    |a * x + b * z| = |a| * |x| + |b| * |z| := by
  rw [← abs_mul, ← abs_mul]
  apply (abs_add_eq_add_abs_iff _ _).2
  have : 0 ≤ (a * x) * (b * z) := by nlinarith [mul_nonneg h h']
  exact mul_nonneg_iff.1 this

theorem Poly.excludes_sound {P : Poly} {u v d : Nat} (h : P.excludes u v d = true) {x z : ℚ}
    (hP : P.Mem x z) (hu : (u : ℚ) ≤ d * |x|) (hv : (v : ℚ) ≤ d * |z|) : False := by
  have hd : (0 : ℚ) ≤ d := by positivity
  have key : ∀ s ∈ P, s.c * d < s.a.natAbs * u + s.b.natAbs * v →
      |(s.a : ℚ) * x + s.b * z| = |(s.a : ℚ)| * |x| + |(s.b : ℚ)| * |z| → False := by
    intro s hs hlt e
    have h1 : (s.c : ℚ) * d < (s.a.natAbs : ℕ) * u + (s.b.natAbs : ℕ) * v := by exact_mod_cast hlt
    rw [cast_natAbs, cast_natAbs] at h1
    have h2 := hP s hs
    unfold Slab.Mem at h2
    rw [e] at h2
    have := mul_le_mul_of_nonneg_left hu (abs_nonneg (s.a : ℚ))
    have := mul_le_mul_of_nonneg_left hv (abs_nonneg (s.b : ℚ))
    have := mul_le_mul_of_nonneg_right h2 hd
    nlinarith
  simp only [Poly.excludes, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    Nat.blt_eq] at h
  rcases h with (⟨⟨s, hs, s1, s2⟩, ⟨t, ht, t1, t2⟩⟩ | ⟨h0, h⟩) | ⟨h0, h⟩
  · rcases le_total 0 (x * z) with hxz | hxz
    · exact key s hs s2 (abs_same (by exact_mod_cast s1) hxz)
    · refine key t ht t2 ?_
      have t1' : (t.a : ℚ) * t.b ≤ 0 := by exact_mod_cast t1
      have := abs_same (a := t.a) (b := -t.b) (x := x) (z := -z) (by linarith) (by linarith)
      simpa using this
  · have := Poly.implies_sound h hP
    simp only [Slab.Mem, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, abs_mul,
      abs_of_nonneg hd, Nat.cast_sub h0] at this
    push_cast at this; linarith
  · have := Poly.implies_sound h hP
    simp only [Slab.Mem, Int.cast_natCast, Int.cast_zero, zero_mul, zero_add, abs_mul,
      abs_of_nonneg hd, Nat.cast_sub h0] at this
    push_cast at this; linarith

namespace Cert
variable {C : Cert}

/-- The numeric side conditions, over the reals. -/
structure Numbers (C : Cert) : Prop where
  B : 0 < C.B
  T : 0 < C.T
  down : 0 < C.down
  downE : C.down ≤ C.E
  Eup : C.E ≤ C.up
  len : 0 < C.phases.length

theorem checkNumbers_sound (h : C.checkNumbers = true) : C.Numbers := by
  simp only [checkNumbers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

theorem box_mem (hN : C.Numbers) (F i G j m : Nat) (x z : ℚ) :
    (C.box F i G j m).Mem x z ↔
      C.T * |x| ≤ F * ((i : ℚ) / C.E) ^ m ∧ C.T * |z| ≤ G * ((j : ℚ) / C.E) ^ m := by
  have hE : (0 : ℚ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  have hEm : (0 : ℚ) < (C.E : ℚ) ^ m := by positivity
  have h1 : |(C.T : ℚ) * C.E ^ m| = C.T * C.E ^ m := abs_of_nonneg (by positivity)
  simp only [box, Poly.Mem, Slab.Mem, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero, zero_add, abs_mul, div_pow,
    ← mul_div_assoc, le_div_iff₀ hEm]
  push_cast
  rw [h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

private theorem pick_eq (hN : C.Numbers) (b : Bool) (x : Nat) :
    (C.pick b x : ℚ) = C.E * ((x : ℚ) / C.E) ^ (bit b).toNat := by
  have hE : (0 : ℚ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  cases b
  · simp [pick, bit]
  · simp only [pick, bit, ite_true]; simp; field_simp

/-- One step in the real plane: each map allowed at counter `y` leads into the next set. -/
theorem maps_of_check (hN : C.Numbers) {p p' : Phase} (hT : C.checkTails p p' = true)
    (hS : ∀ i < 2 * C.D + 2, C.checkState p p' ((i : Int) - C.D - 1) = true) (y : Int) {x z : ℚ}
    (h : (C.polyAt p y).Mem x z) :
    (C.polyAt p' (y + bit p.kind.inc)).Mem (C.A / C.B * x) (C.A / C.B * (z / 2)) ∧
    (0 ≤ y → (C.polyAt p' (-y - bit p.kind.off)).Mem (C.A / C.B * z)
      (C.A / C.B * ((z + sign p.kind.swapAdd * x) / 2))) ∧
    (y < 0 → (C.polyAt p' (y + bit p.kind.inc)).Mem (C.A / C.B * x)
      (C.A / C.B * ((z + sign p.kind.keepAdd * x) / 2))) := by
  have hB : (0 : ℚ) < C.B := by exact_mod_cast hN.B
  have hE : (0 : ℚ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  by_cases hy : -(C.D : Int) - 1 ≤ y ∧ y ≤ C.D
  · have hs := hS (y + C.D + 1).toNat (by omega)
    rw [show (((y + C.D + 1).toNat : Int) - C.D - 1) = y by omega] at hs
    simp only [checkState, Bool.and_eq_true] at hs
    have h2B : 0 < 2 * C.B := by have := hN.B; omega
    refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
    · convert Poly.maps_sound hs.1 h2B h using 1 <;> push_cast <;> field_simp <;> ring
    · have := hs.2; rw [ite_eq_left h0] at this
      convert Poly.maps_sound this h2B h using 1 <;> push_cast <;> field_simp <;> ring
    · have := hs.2; rw [ite_eq_right (by omega)] at this
      convert Poly.maps_sound this h2B h using 1 <;> push_cast <;> field_simp <;> ring
  · simp only [checkTails, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
    obtain ⟨α, hα⟩ : ∃ α : ℚ, (C.up : ℚ) / C.E = α := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℚ, (C.down : ℚ) / C.E = β := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : ℚ, (C.A : ℚ) / C.B = L := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [← hL]; positivity
    have hβ0 : 0 < β := hβ ▸ div_pos (by exact_mod_cast hN.down) hE
    have hβα : β ≤ α := hα ▸ hβ ▸
      div_le_div_of_nonneg_right (by exact_mod_cast hN.downE.trans hN.Eup) hE.le
    rw [hL]
    have hα0 : 0 < α := hβ0.trans_le hβα
    have hA : (C.A : ℚ) = L * C.B := by rw [← hL]; field_simp
    have hBE : (0 : ℚ) < C.B * C.E := by positivity
    have hi := bit_cases p.kind.inc
    have ho := bit_cases p.kind.off
    have half : ∀ σ : Bool, |L * ((z + sign σ * x) / 2)| ≤ L / 2 * (|x| + |z|) := fun σ => by
      have : |z + sign σ * x| ≤ |x| + |z| := by
        refine (abs_add_le _ _).trans ?_
        rcases sign_cases σ with e | e <;> simp [e, add_comm]
      rw [abs_mul, abs_of_nonneg hL0, abs_div, abs_two]
      linarith [mul_le_mul_of_nonneg_left this hL0]
    have hx : |L * x| = L * |x| := by rw [abs_mul, abs_of_nonneg hL0]
    have hz : |L * z| = L * |z| := by rw [abs_mul, abs_of_nonneg hL0]
    have hz2 : |L * (z / 2)| = L / 2 * |z| := by
      rw [abs_mul, abs_of_nonneg hL0, abs_div, abs_two]; ring
    have hT0 : (0 : ℚ) ≤ C.T := by positivity
    by_cases hpos : (C.D : Int) < y
    · -- large positive counter
      obtain ⟨m, hm⟩ : ∃ m : ℕ, y = C.D + 1 + m := ⟨(y - C.D - 1).toNat, by omega⟩
      rw [polyAt, ite_eq_left hpos, show (y - C.D - 1).toNat = m by omega, box_mem hN, hα, hβ] at h
      obtain ⟨h1, h2⟩ := h
      have hm1 : β ^ m ≤ α ^ m := pow_le_pow_left₀ hβ0.le hβα m
      have r1 : L * p.fp ≤ p'.fp * α ^ (bit p.kind.inc).toNat := by
        have : (C.A : ℚ) * p.fp * C.E ≤ C.B * p'.fp * C.pick p.kind.inc C.up := by exact_mod_cast t1
        rw [pick_eq hN, hα, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r2 : L / 2 * p.gp ≤ p'.gp * β ^ (bit p.kind.inc).toNat := by
        have : (C.A : ℚ) * p.gp * C.E ≤ 2 * C.B * p'.gp * C.pick p.kind.inc C.down := by
          exact_mod_cast t2
        rw [pick_eq hN, hβ, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r3 : L * p.gp ≤ p'.fm * β ^ (bit p.kind.off).toNat := by
        have : (C.A : ℚ) * p.gp * C.E ≤ C.B * p'.fm * C.pick p.kind.off C.down := by exact_mod_cast t3
        rw [pick_eq hN, hβ, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r4 : L / 2 * (p.fp + p.gp) ≤ p'.gm * α ^ (bit p.kind.off).toNat := by
        have : (C.A : ℚ) * (p.fp + p.gp) * C.E ≤ 2 * C.B * p'.gm * C.pick p.kind.off C.up := by
          exact_mod_cast t4
        rw [pick_eq hN, hα, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have hαm : 0 ≤ α ^ m := by positivity
      have hβm : 0 ≤ β ^ m := by positivity
      refine ⟨?_, fun _ => ?_, fun h0 => by omega⟩
      · rw [polyAt, ite_eq_left (by omega),
          show (y + bit p.kind.inc - C.D - 1).toNat = m + (bit p.kind.inc).toNat by omega, box_mem hN, hα, hβ,
          hx, hz2, pow_add, pow_add]
        constructor
        · linarith [mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left r1 hαm]
        · linarith [mul_le_mul_of_nonneg_left h2 hL0, mul_le_mul_of_nonneg_left r2 hβm]
      · rw [polyAt, ite_eq_right (by omega), ite_eq_left (by omega),
          show (-(-y - bit p.kind.off) - C.D - 1).toNat = m + (bit p.kind.off).toNat by omega,
          box_mem hN, hα, hβ, hz, pow_add, pow_add]
        constructor
        · linarith [mul_le_mul_of_nonneg_left h2 hL0, mul_le_mul_of_nonneg_left r3 hβm]
        · have g1 : (p.gp : ℚ) * β ^ m ≤ p.gp * α ^ m := by gcongr
          linarith [mul_le_mul_of_nonneg_left (half p.kind.swapAdd) hT0,
            mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left (h2.trans g1) hL0,
            mul_le_mul_of_nonneg_left r4 hαm]
    · -- large negative counter
      obtain ⟨m, hm⟩ : ∃ m : ℕ, y + bit p.kind.inc = -(C.D + 1 + m) :=
        ⟨(-(y + bit p.kind.inc) - C.D - 1).toNat, by omega⟩
      rw [polyAt, ite_eq_right hpos, ite_eq_left (by omega),
        show (-y - C.D - 1).toNat = m + (bit p.kind.inc).toNat by omega, box_mem hN, hα, hβ] at h
      obtain ⟨h1, h2⟩ := h
      have hm1 : β ^ (m + (bit p.kind.inc).toNat) ≤ α ^ (m + (bit p.kind.inc).toNat) :=
        pow_le_pow_left₀ hβ0.le hβα _
      have g1 : (p.fm : ℚ) * β ^ (m + (bit p.kind.inc).toNat) ≤
        p.fm * α ^ (m + (bit p.kind.inc).toNat) := by gcongr
      have r5 : L * p.fm * β ^ (bit p.kind.inc).toNat ≤ p'.fm := by
        have : (C.A : ℚ) * p.fm * C.pick p.kind.inc C.down ≤ C.B * p'.fm * C.E := by exact_mod_cast t5
        rw [pick_eq hN, hβ, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have r6 : L / 2 * (p.fm + p.gm) * α ^ (bit p.kind.inc).toNat ≤ p'.gm := by
        have : (C.A : ℚ) * (p.fm + p.gm) * C.pick p.kind.inc C.up ≤ 2 * C.B * p'.gm * C.E := by
          exact_mod_cast t6
        rw [pick_eq hN, hα, hA] at this
        exact le_of_mul_le_mul_right (by linarith) hBE
      have hαm : 0 ≤ α ^ m := by positivity
      have hβm : 0 ≤ β ^ m := by positivity
      have h1' := h1.trans g1
      rw [pow_add] at h1 h2 h1'
      have hf : C.T * (L * |x|) ≤ p'.fm * β ^ m := by
        linarith [mul_le_mul_of_nonneg_left h1 hL0, mul_le_mul_of_nonneg_left r5 hβm]
      have hg : C.T * (L / 2 * (|x| + |z|)) ≤ p'.gm * α ^ m := by
        linarith [mul_le_mul_of_nonneg_left h1' hL0, mul_le_mul_of_nonneg_left h2 hL0,
          mul_le_mul_of_nonneg_left r6 hαm]
      have e : C.polyAt p' (y + bit p.kind.inc) = C.box p'.fm C.down p'.gm C.up m := by
        rw [polyAt, ite_eq_right (by omega), ite_eq_left (by omega),
          show (-(y + bit p.kind.inc) - C.D - 1).toNat = m by omega]
      refine ⟨?_, fun h0 => by omega, fun _ => ?_⟩
      · rw [e, box_mem hN, hα, hβ, hx, hz2]
        refine ⟨hf, le_trans ?_ hg⟩
        have := abs_nonneg x
        gcongr; linarith
      · rw [e, box_mem hN, hα, hβ, hx]
        exact ⟨hf, (mul_le_mul_of_nonneg_left (half _) hT0).trans hg⟩

theorem phase_mod (k : Nat) : C.phase (k % C.phases.length) = C.phase k := by simp [phase]

theorem phase_mod_succ (k : Nat) : C.phase (k % C.phases.length + 1) = C.phase (k + 1) := by
  simp [phase]

/-- What `check` says, phase by phase (so that a long check can be split). -/
structure Valid (C : Cert) : Prop where
  numbers : C.checkNumbers = true
  phases : ∀ k < C.phases.length, C.checkPhase k = true

theorem Valid.of_check (h : C.check = true) : C.Valid := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, h.2⟩

/-- The certificate is about the rule `r`. -/
def Describes (C : Cert) (r : Rule) : Prop := ∀ k, r k = (C.phase k).kind

/-- soundness of the checker: if `f` is odd and `t (f, g)` lies in the set of phase 0 and the
starting counter, then after `n` steps `L^n t (f, g)` lies in the set of phase `n` and the current
counter. -/
theorem invariant (hC : C.Valid) {r : Rule} (hr : C.Describes r) (s : State) (hf : s.f % 2 = 1) (t : ℚ)
    (h0 : (C.polyAt (C.phase 0) s.y).Mem (t * s.f) (t * s.g)) (n : Nat) :
    (C.polyAt (C.phase n) (run r s n).y).Mem (((C.A : ℚ) / C.B) ^ n * t * (run r s n).f)
      (((C.A : ℚ) / C.B) ^ n * t * (run r s n).g) := by
  have hN := checkNumbers_sound hC.numbers
  induction n with
  | zero => simpa [run] using h0
  | succ n ih =>
    have hp := hC.phases (n % C.phases.length) (Nat.mod_lt _ hN.len)
    simp only [checkPhase, phase_mod, phase_mod_succ, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hp
    obtain ⟨m1, m2, m3⟩ := maps_of_check hN hp.1 hp.2 _ ih
    have hc := step_cases (r n) (run r s n) (run_odd r s hf n)
    show (C.polyAt _ (step _ _).y).Mem (_ * ((step _ _).f : ℚ)) (_ * ((step _ _).g : ℚ))
    rw [← hr n] at m1 m2 m3
    rcases hc with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩
    · have e3' := congrArg (Int.cast : Int → ℚ) e3
      push_cast at e3'
      rw [e1, e2]; convert m1 using 1
      · ring
      · rw [← e3']; ring
    · have e3' := congrArg (Int.cast : Int → ℚ) e3
      push_cast at e3'
      rw [e1, e2]; convert m2 hy using 1
      · ring
      · rw [pow_succ]; linear_combination (C.A / C.B : ℚ) ^ n * (C.A / C.B) * t / 2 * e3'
    · have e3' := congrArg (Int.cast : Int → ℚ) e3
      push_cast at e3'
      rw [e1, e2]; convert m3 hy using 1
      · ring
      · rw [pow_succ]; linear_combination (C.A / C.B : ℚ) ^ n * (C.A / C.B) * t / 2 * e3'

theorem checkStart_sound {lo hi : Int} {d e : Nat} (h : C.checkStart lo hi d e = true) (hd : 0 < d)
    {x z : ℚ} (hx0 : 0 ≤ x) (hx : e * x ≤ d) (h1 : lo * x ≤ d * z) (h2 : d * z ≤ hi * x) :
    (C.polyAt (C.phase 0) 0).Mem x z := by
  intro s hs
  have := List.all_eq_true.1 h s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have a : (((s.a * d + s.b * lo).natAbs : ℕ) : ℚ) ≤ s.c * e := by exact_mod_cast this.1
  have b : (((s.a * d + s.b * hi).natAbs : ℕ) : ℚ) ≤ s.c * e := by exact_mod_cast this.2
  rw [cast_natAbs, abs_le] at a b
  push_cast at a b
  have hcx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℚ) s.c)
  have a1 := mul_le_mul_of_nonneg_right a.1 hx0
  have a2 := mul_le_mul_of_nonneg_right a.2 hx0
  have b1 := mul_le_mul_of_nonneg_right b.1 hx0
  have b2 := mul_le_mul_of_nonneg_right b.2 hx0
  unfold Slab.Mem
  refine le_of_mul_le_mul_right ?_ hd'
  rw [← abs_of_pos hd', ← abs_mul, abs_of_pos hd', abs_le]
  rcases le_total 0 (s.b : ℚ) with hb | hb
  · have := mul_le_mul_of_nonneg_left h1 hb
    have := mul_le_mul_of_nonneg_left h2 hb
    constructor <;> linarith
  · have := mul_le_mul_of_nonpos_left h1 hb
    have := mul_le_mul_of_nonpos_left h2 hb
    constructor <;> linarith

theorem tailExcludes_sound (hN : C.Numbers) {S G s g d m₀ : Nat} (h : C.tailExcludes S G s g d m₀ = true)
    (m : Nat) {a b : ℚ} (h1 : C.T * a ≤ S * ((C.down : ℚ) / C.E) ^ m)
    (h2 : C.T * b ≤ G * ((C.up : ℚ) / C.E) ^ m) (ha : (s : ℚ) ≤ d * a) (hb : (g : ℚ) ≤ d * b) :
    False := by
  have hE : (0 : ℚ) < C.E := by exact_mod_cast lt_of_lt_of_le hN.down hN.downE
  have hT0 : (0 : ℚ) ≤ C.T := by positivity
  have hd : (0 : ℚ) ≤ d := by positivity
  simp only [tailExcludes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases le_or_gt m₀ m with hm | hm
  · have a1 : (S : ℚ) * C.down ^ m₀ * d < s * C.T * C.E ^ m₀ := by exact_mod_cast h.1
    have a2 : (S : ℚ) * ((C.down : ℚ) / C.E) ^ m₀ * d < s * C.T := by
      rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; exact a1
    have a3 : ((C.down : ℚ) / C.E) ^ m ≤ ((C.down : ℚ) / C.E) ^ m₀ :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one hE).2 (by exact_mod_cast hN.downE)) hm
    have a4 : (S : ℚ) * ((C.down : ℚ) / C.E) ^ m ≤ S * ((C.down : ℚ) / C.E) ^ m₀ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left ha hT0, mul_le_mul_of_nonneg_left (h1.trans a4) hd]
  · have h' := h.2.resolve_left (by omega)
    have a1 : (G : ℚ) * C.up ^ (m₀ - 1) * d < g * C.T * C.E ^ (m₀ - 1) := by exact_mod_cast h'
    have a2 : (G : ℚ) * ((C.up : ℚ) / C.E) ^ (m₀ - 1) * d < g * C.T := by
      rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; exact a1
    have a3 : ((C.up : ℚ) / C.E) ^ m ≤ ((C.up : ℚ) / C.E) ^ (m₀ - 1) :=
      pow_le_pow_right₀ ((one_le_div hE).2 (by exact_mod_cast hN.Eup)) (by omega)
    have a4 : (G : ℚ) * ((C.up : ℚ) / C.E) ^ m ≤ G * ((C.up : ℚ) / C.E) ^ (m₀ - 1) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hb hT0, mul_le_mul_of_nonneg_left (h2.trans a4) hd]

theorem excludes_sound (hN : C.Numbers) {p : Phase} {u v d : Nat} (h : C.excludes p u v d = true)
    (y : Int) {x z : ℚ} (hP : (C.polyAt p y).Mem x z) (hu : (u : ℚ) ≤ d * |x|)
    (hv : (v : ℚ) ≤ d * |z|) : False := by
  simp only [excludes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  unfold polyAt at hP
  split_ifs at hP with h1 h2
  · rw [box_mem hN] at hP
    exact tailExcludes_sound hN h.1.1 _ hP.2 hP.1 hv hu
  · rw [box_mem hN] at hP
    exact tailExcludes_sound hN h.1.2 _ hP.1 hP.2 hu hv
  · exact Poly.excludes_sound (h.2 _ (by omega)) hP hu hv

/-- The inputs covered by a start check: `0 ≤ t f ≤ d / e` and `lo f ≤ d g ≤ hi f`. -/
theorem start_mem {lo hi : Int} {d e : Nat} (h : C.checkStart lo hi d e = true) (hd : 0 < d) {f g : Int}
    {t : ℚ} (ht : 0 ≤ t) (h0 : 0 ≤ f) (hf : e * (t * f) ≤ d) (h1 : lo * f ≤ d * g) (h2 : d * g ≤ hi * f) :
    (C.polyAt (C.phase 0) (start f g).y).Mem (t * (start f g).f) (t * (start f g).g) := by
  have h0' : (0 : ℚ) ≤ f := by exact_mod_cast h0
  have h1' : (lo : ℚ) * f ≤ d * g := by exact_mod_cast h1
  have h2' : (d : ℚ) * g ≤ hi * f := by exact_mod_cast h2
  refine checkStart_sound h hd (by simp only [start]; positivity) hf ?_ ?_ <;> simp only [start]
  · linarith [mul_le_mul_of_nonneg_left h1' ht]
  · linarith [mul_le_mul_of_nonneg_left h2' ht]

/-- if no set of phase `n` has a point with `d |x| ≥ u`, `d |z| ≥ v`, and `L^n t` is large enough,
then no run from a start with odd `f` and `t (f, g) ∈ K` has `|f| ≥ q` and `|g| ≥ q'` after `n` steps. -/
theorem not_large (hC : C.Valid) {r : Rule} (hr : C.Describes r) (s : State) (hf : s.f % 2 = 1) {t : ℚ}
    (ht : 0 ≤ t) (h0 : (C.polyAt (C.phase 0) s.y).Mem (t * s.f) (t * s.g)) {n u v d : Nat} {q q' : Int}
    (hx : C.excludes (C.phase n) u v d = true)
    (hu : (u : ℚ) ≤ d * (((C.A : ℚ) / C.B) ^ n * t * q)) (hv : (v : ℚ) ≤ d * (((C.A : ℚ) / C.B) ^ n * t * q')) :
    |(run r s n).f| < q ∨ |(run r s n).g| < q' := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have hs : (0 : ℚ) ≤ ((C.A : ℚ) / C.B) ^ n * t := by positivity
  have h1 : (q : ℚ) ≤ |((run r s n).f : ℚ)| := by exact_mod_cast hcon.1
  have h2 : (q' : ℚ) ≤ |((run r s n).g : ℚ)| := by exact_mod_cast hcon.2
  refine excludes_sound (checkNumbers_sound hC.numbers) hx _ (invariant hC hr s hf t h0 n)
    (hu.trans ?_) (hv.trans ?_) <;> rw [abs_mul, abs_of_nonneg hs] <;> gcongr

/-- if the checker accepts a certificate for the rule, the start `(lo, hi, d)` and the end
`(n, M, q, q')`, then for every odd `f` with `0 ≤ f ≤ M` and `lo f ≤ d g ≤ hi f`, after `n` steps
`|f| < q` or `|g| < q'`. -/
theorem final_sound (hC : C.Valid) {r : Rule} (hr : C.Describes r) {lo hi : Int} {d : Nat}
    (hs : C.checkStart lo hi d d = true) (hd : 0 < d) {n M q q' : Nat} (hM : 0 < M)
    (hx : C.final n M q q' = true) {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ f) (hfM : f ≤ M)
    (h1 : lo * f ≤ d * g) (h2 : d * g ≤ hi * f) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' := by
  have hB : (0 : ℚ) < C.B := by exact_mod_cast (checkNumbers_sound hC.numbers).B
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have hf' : (M : ℚ)⁻¹ * f ≤ 1 := by
    rw [inv_mul_le_iff₀ hM', mul_one]; exact_mod_cast hfM
  refine not_large hC hr _ hf (t := (M : ℚ)⁻¹) (by positivity)
    (start_mem hs hd (by positivity) h0 (mul_le_of_le_one_right (by positivity) hf') h1 h2) hx ?_ ?_ <;>
    (apply le_of_eq; push_cast; rw [div_pow]; field_simp)

/-- From `L^Y ≥ 2^X` and `(u / d)^X L^Z ≤ L^W` to the scale condition for all sizes. -/
theorem scale_of_linear {A B X Y Z W u d : Nat} (hB : 0 < B) (hAB : B ≤ A) (hX : 0 < X)
    (h1 : 2 ^ X * B ^ Y ≤ A ^ Y) (h2 : u ^ X * A ^ Z * B ^ W ≤ d ^ X * B ^ Z * A ^ W)
    {b n : Nat} (h : Y * b + W ≤ X * n + Z) : (u : ℚ) * 2 ^ b ≤ d * ((A : ℚ) / B) ^ n := by
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  obtain ⟨L, hL⟩ : ∃ L : ℚ, (A : ℚ) / B = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hL ▸ (one_le_div hB').2 (by exact_mod_cast hAB)
  have hA : (A : ℚ) = L * B := by rw [← hL]; field_simp
  have h1' : (2 : ℚ) ^ X ≤ L ^ Y := by
    have : (2 : ℚ) ^ X * B ^ Y ≤ A ^ Y := by exact_mod_cast h1
    rw [hA, mul_pow] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have h2' : (u : ℚ) ^ X * L ^ Z ≤ d ^ X * L ^ W := by
    have : (u : ℚ) ^ X * A ^ Z * B ^ W ≤ d ^ X * B ^ Z * A ^ W := by exact_mod_cast h2
    rw [hA, mul_pow L, mul_pow L] at this
    exact le_of_mul_le_mul_right (a := (B : ℚ) ^ Z * B ^ W) (by linarith) (by positivity)
  have key : ((u : ℚ) * 2 ^ b) ^ X ≤ (d * L ^ n) ^ X := by
    have hZ : (0 : ℚ) < L ^ Z := by positivity
    refine le_of_mul_le_mul_right ?_ hZ
    calc ((u : ℚ) * 2 ^ b) ^ X * L ^ Z = (u ^ X * L ^ Z) * (2 ^ X) ^ b := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b X]; ring
      _ ≤ (d ^ X * L ^ W) * (L ^ Y) ^ b := by gcongr
      _ = d ^ X * L ^ (Y * b + W) := by rw [← pow_mul]; ring
      _ ≤ d ^ X * L ^ (X * n + Z) := by gcongr
      _ = (d * L ^ n) ^ X * L ^ Z := by rw [mul_pow (d : ℚ), ← pow_mul, mul_comm n X]; ring
  rw [hL]
  exact le_of_pow_le_pow_left₀ hX.ne' (by positivity) key

/-- The finite check behind a bound for all sizes: `L^Y ≥ 2^X`, `(u e₀ / (d d₀))^X L^Z ≤ L^W`, and every phase
excludes the corner `(q u / d, q' u / d)`. -/
def linear (C : Cert) (d₀ e₀ X Y Z W u d q q' : Nat) : Bool :=
  decide (C.B ≤ C.A) && decide (0 < X) && decide (0 < e₀) && decide (0 < d₀) &&
  decide (2 ^ X * C.B ^ Y ≤ C.A ^ Y) &&
  decide ((u * e₀) ^ X * C.A ^ Z * C.B ^ W ≤ (d * d₀) ^ X * C.B ^ Z * C.A ^ W) &&
  (List.range C.phases.length).all fun k => C.excludes (C.phase k) (q * u) (q' * u) d

/-- a bound for all sizes: if the checker accepts, then for odd `0 ≤ f ≤ 2^b` and `lo f ≤ d₀ g ≤ hi f`,
after `n` steps with `Y b + W ≤ X n + Z` we have `|f| < q` or `|g| < q'`. -/
theorem linear_sound (hC : C.Valid) {r : Rule} (hr : C.Describes r) {lo hi : Int} {d₀ e₀ : Nat}
    (hs : C.checkStart lo hi d₀ e₀ = true) {X Y Z W u d q q' : Nat}
    (hl : C.linear d₀ e₀ X Y Z W u d q q' = true) {b n : Nat} (h : Y * b + W ≤ X * n + Z)
    {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ f) (hfM : f ≤ 2 ^ b) (h1 : lo * f ≤ d₀ * g) (h2 : d₀ * g ≤ hi * f) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' := by
  have hN := checkNumbers_sound hC.numbers
  simp only [linear, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨⟨⟨⟨hAB, hX⟩, he⟩, hd⟩, l1⟩, l2⟩, hx⟩ := hl
  have hx' := hx _ (Nat.mod_lt n hN.len)
  rw [phase_mod] at hx'
  have he' : (0 : ℚ) < e₀ := by exact_mod_cast he
  have s := scale_of_linear hN.B hAB hX l1 l2 h
  have s' : (u : ℚ) ≤ d * (((C.A : ℚ) / C.B) ^ n * (d₀ / (e₀ * 2 ^ b))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    push_cast at s; linarith
  have hf' : (f : ℚ) ≤ 2 ^ b := by exact_mod_cast hfM
  refine not_large hC hr _ hf (t := d₀ / (e₀ * 2 ^ b)) (by positivity)
    (start_mem hs hd (by positivity) h0 ?_ h1 h2) hx' ?_ ?_
  · rw [show (e₀ : ℚ) * (d₀ / (e₀ * 2 ^ b) * f) = d₀ * f / 2 ^ b by field_simp,
      div_le_iff₀ (by positivity)]
    gcongr
  · have := mul_le_mul_of_nonneg_left s' (Nat.cast_nonneg (α := ℚ) q)
    push_cast; linarith
  · have := mul_le_mul_of_nonneg_left s' (Nat.cast_nonneg (α := ℚ) q')
    push_cast; linarith

end Cert

/-! ## Inputs -/

/-- The inputs: `f` odd, `0 ≤ f ≤ 2^b`, `0 ≤ g ≤ f (1 + 2^-16)`. -/
structure Input (b : Nat) (f g : Int) : Prop where
  odd : f % 2 = 1
  f_le : f ≤ 2 ^ b
  g_nonneg : 0 ≤ g
  g_le : 65536 * g ≤ 65537 * f

theorem Input.of_le {b : Nat} {f g : Int} (hf : f % 2 = 1) (h0 : 0 ≤ g) (hg : g ≤ f) (hM : f ≤ 2 ^ b) :
    Input b f g := ⟨hf, hM, h0, by omega⟩

theorem Input.f_nonneg {b : Nat} {f g : Int} (h : Input b f g) : 0 ≤ f := by
  have := h.g_nonneg; have := h.g_le; omega

/-- `linear_sound` for the standard inputs. -/
theorem Cert.input_bound {C : Cert} (hC : C.Valid) {r : Rule} (hr : C.Describes r)
    (hs : C.checkStart 0 65537 65536 65536 = true) {X Y Z W u d q q' : Nat}
    (hl : C.linear 65536 65536 X Y Z W u d q q' = true) {b n : Nat} (h : Y * b + W ≤ X * n + Z)
    {f g : Int} (hi : Input b f g) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' :=
  Cert.linear_sound hC hr hs hl h hi.odd hi.f_nonneg hi.f_le (by have := hi.g_nonneg; omega) hi.g_le

/-- `final_sound` for the standard inputs. -/
theorem Cert.input_final {C : Cert} (hC : C.Valid) {r : Rule} (hr : C.Describes r)
    (hs : C.checkStart 0 65537 65536 65536 = true) {n b q q' : Nat}
    (hx : C.final n (2 ^ b) q q' = true) {f g : Int} (hi : Input b f g) :
    |(run r (start f g) n).f| < q ∨ |(run r (start f g) n).g| < q' :=
  Cert.final_sound hC hr hs (by decide) (by positivity) hx hi.odd hi.f_nonneg
    (by exact_mod_cast hi.f_le) (by have := hi.g_nonneg; omega) hi.g_le

theorem or_zero {a g : Int} {q : Nat} (h : |a| < q ∨ |g| < (1 : ℕ)) : |a| < q ∨ g = 0 :=
  h.imp_right fun h => by simpa using h

/-- An odd number is not zero. -/
theorem g_lt_of_lt_one {r : Rule} {s : State} (hf : s.f % 2 = 1) {n q : Nat}
    (h : |(run r s n).f| < (1 : ℕ) ∨ |(run r s n).g| < q) : |(run r s n).g| < q := by
  refine h.resolve_left fun h => ?_
  have := run_odd r s hf n
  rw [abs_lt] at h; omega

theorem g_zero_of_lt_one {r : Rule} {s : State} (hf : s.f % 2 = 1) {n : Nat}
    (h : |(run r s n).f| < (1 : ℕ) ∨ |(run r s n).g| < (1 : ℕ)) : (run r s n).g = 0 := by
  simpa using g_lt_of_lt_one hf h

/-- For coprime inputs "`|f| < 3` or `g = 0`" means `f = ±1`. -/
theorem unit_of_lt_three {r : Rule} {s : State} (hf : s.f % 2 = 1) (hc : Int.gcd s.f s.g = 1) {n : Nat}
    (h : |(run r s n).f| < (3 : ℕ) ∨ (run r s n).g = 0) : (run r s n).f = 1 ∨ (run r s n).f = -1 := by
  have := run_odd r s hf n
  rcases h with h | h
  · rw [abs_lt] at h; omega
  · have := natAbs_f_of_g_zero r s hf n h
    omega

/-!
## How many steps the rule of period three needs

A certificate for `periodThree`: 57 polygons of 667 slabs in three phases, invariant at the
rate `L = 1.299237` (the checker above), so that for odd `f ≤ 2^b` and `0 ≤ g ≤ f (1 + 2^-16)`, `g = 0` after
`n` steps when `188 b + 1 ≤ 71 n` (`periodThree_zero`), and `f = ±1` for coprime inputs when
`188 b ≤ 71 n + 196` (`periodThree_unit`).

The polygons were found by a floating-point search, which is not trusted, and are copied from
crypto-notes' note 000002 (`proofs/NistP/Inversion/CountDataThree.lean`, written by
`tools-divstep/polygons.py three 9 0 1.00002 1.29924 1299237 1000000 Three CountDataThree.lean`, CC0).
-/

namespace Three

/-- The slab `|a x + b z| ≤ 2^30`. -/
@[reducible] def s (a : Nat) (b : Int) : Slab := ⟨a, b, 1073741824⟩

def k0m9 : Poly :=
  [s 270675500578 161147, s 197986526109 16919780, s 183172185386 19962660,
   s 171273171886 21415116, s 8630639 (-34522557), s 308254821655 (-10932933),
   s 300499544962 (-8539978)]
def k0m8 : Poly :=
  [s 150237836688 19601597, s 141476152035 27685113, s 84524728274 44330625,
   s 60269951353 48945506, s 29032060 (-55066593), s 2209387065 (-54888704),
   s 49049361935 (-50432126), s 63821931632 (-47432398), s 99113232612 (-40069689),
   s 134351541604 (-29769638), s 136012213980 (-28729981), s 168301966686 (-2113394),
   s 170238916924 (-195337)]
def k0m7 : Poly :=
  [s 74203810072 353420, s 54260510686 37107598, s 50196333870 43781088, s 39542609193 54180246,
   s 8346693494 76915004, s 7874876867 76868075, s 710641259 75981850, s 72182001141 (-49408631),
   s 91086139638 (-40176783), s 82388230659 (-18729444)]
def k0m6 : Poly :=
  [s 41167938357 42989223, s 37065407556 73171670, s 36389544192 76828585, s 34611829765 79757460,
   s 16502524591 107303925, s 63661556 (-120750129), s 632022323 (-120379109),
   s 13516269712 (-110570526), s 17541887624 (-104026320), s 34928043245 (-74987378),
   s 37314448767 (-63009130), s 46140940148 (-4634988), s 46670102339 (-428404)]
def k0m5 : Poly :=
  [s 20342162859 775102, s 14839568607 81382494, s 13718997184 96018452, s 10788368391 118825356,
   s 2218834763 168660237, s 2121969779 168583146, s 158365380 166639521,
   s 19811939781 (-108360493), s 25006023303 (-88050864), s 22604179700 (-41076463)]
def k0m4 : Poly :=
  [s 11244679848 94281774, s 10091037016 160476379, s 9902244559 168496538, s 9412085207 174919997,
   s 4480133041 234618978, s 139442702 (-264488105), s 231016935 (-264009328),
   s 3857830857 (-241891554), s 4908810313 (-228145224), s 9647251209 (-164458496),
   s 10289975924 (-138188414), s 12653692178 (-10165220), s 12794722393 (-939553)]
def k0m3 : Poly :=
  [s 5575930687 1699914, s 3990086504 178483940, s 3668845744 210582776, s 2843549238 260601716,
   s 457669345 369385470, s 36530676 (-365465308), s 5483303212 (-237650711),
   s 6931512431 (-192036903), s 6932169157 (-192001907), s 6236204888 (-90086805)]
def k0m2 : Poly :=
  [s 2992193751 206773982, s 2612416013 351948618, s 2552964398 369538023, s 2412427007 383625626,
   s 1134427372 502352381, s 294695006 (-573848469), s 1384532409 (-520104761),
   s 1564625047 (-500356483), s 2802530854 (-360681995), s 2953523526 (-303067789),
   s 3478682682 (-22293843), s 3508493165 (-2060579)]
def k0m1 : Poly :=
  [s 1526974816 3728164, s 922600980 391441885, s 803735951 461839416, s 529492861 571538407,
   s 195382109 (-799555363), s 1617225906 (-521203433), s 1992359954 (-421165552),
   s 2049842497 (-394139945), s 1796054389 (-197573791)]
def k0p0 : Poly :=
  [s 626734458 446997806, s 154616030 919106792, s 148762927 922389471, s 93311321 (-1000712965),
   s 490051649 (-1126468555), s 613161666 (-1042406865), s 838242895 (-842331105),
   s 930590148 (-713935762), s 1067806860 (-504254873), s 975049706 (-48893721),
   s 963808189 (-4519158)]
def k0p1 : Poly :=
  [s 696247624 13599309, s 420674089 1427871523, s 405225983 1501064358, s 385937889 1528838898,
   s 226743082 1697267493, s 2259579 (-1923097220), s 24446860 (-1901205692),
   s 332336417 (-1536295226), s 395514688 (-1437713299), s 548678173 (-720694441), s 698519892 0]
def k0p2 : Poly :=
  [s 285769204 1630524130, s 230919708 2069311319, s 195720942 2236643844, s 1864082 3057677796,
   s 98786896 (-3394534986), s 256960186 (-3895063527), s 266009213 (-3876544987),
   s 279580481 (-3802411383), s 382209724 (-3072590452), s 424316873 (-2604239820),
   s 486882941 (-1839382042), s 444588892 (-178350744), s 439463149 (-16484634)]
def k0p3 : Poly :=
  [s 317464799 49606512, s 191812813 5208479641, s 184769012 5475466820, s 175974309 5576780644,
   s 103386991 6191161485, s 1030290 (-7014925750), s 11146921 (-6935071521),
   s 151533894 (-5603979263), s 180340997 (-5244379712), s 250178241 (-2628893611), s 318500875 0]
def k0p4 : Poly :=
  [s 130300858 5947700192, s 105291388 7548274265, s 89241970 8158656949, s 849957 11153561288,
   s 45043403 (-12382322971), s 117164944 (-14208112387), s 121290987 (-14140561886),
   s 127479015 (-13870143043), s 174274395 (-11207958526), s 193473796 (-9499545205),
   s 222001756 (-6709555978), s 202717135 (-650574090), s 200379974 (-60131378)]
def k0p5 : Poly :=
  [s 144752952 180950811, s 87459999 18999090411, s 84248269 19972985656, s 80238189 20342550410,
   s 47140887 22583641469, s 469776 (-25588505234), s 5082610 (-25297219136),
   s 69094207 (-20441763435), s 82229248 (-19130043923), s 114072612 (-9589475401), s 145225367 0]
def k0p6 : Poly :=
  [s 59412678 21695562138, s 48009226 27534012819, s 40691247 29760519708, s 387551 40685100820,
   s 20538231 (-45167282938), s 53423156 (-51827256786), s 55304489 (-51580851275),
   s 58126015 (-50594438271), s 79463088 (-40883526870), s 88217349 (-34651708495),
   s 101225111 (-24474600928), s 92431992 (-2373114000), s 91366327 (-219342605)]
def k0p7 : Poly :=
  [s 66002332 660058414, s 39878730 69303416990, s 38414292 72855916969, s 36585835 74203986782,
   s 21494611 82378865937, s 214202 (-93339776274), s 2317494 (-92277245307),
   s 31504565 (-74565888403), s 37493689 (-69781099113), s 52013160 (-34979748927), s 66217737 0]
def k0p8 : Poly :=
  [s 27090123 79139398633, s 21890544 100436448828, s 18553799 108558128971, s 176710 148407973564,
   s 9364722 (-164757731875), s 24359109 (-189051470930), s 25216931 (-188152651909),
   s 26503449 (-184554490614), s 36232415 (-149131776807), s 40224056 (-126399830272),
   s 46155144 (-89276562040), s 42145786 (-8656462261), s 41659880 (-800101042)]
def k0p9 : Poly :=
  [s 30094777 2407710185, s 18183319 252799660543, s 17515587 265758196037,
   s 16681873 270675581152, s 9800798 300495274973, s 97669 (-340477638510),
   s 1056697 (-336601819978), s 14364990 (-271995697979), s 17095823 (-254542112559),
   s 23716199 (-127596430866), s 30192994 0]
def phase0 : Phase :=
  ⟨⟨false, false, false, false⟩,
   [k0m9, k0m8, k0m7, k0m6, k0m5, k0m4, k0m3, k0m2, k0m1, k0p0, k0p1, k0p2, k0p3, k0p4, k0p5, k0p6, k0p7, k0p8, k0p9],
   60907775988, 2125375, 2225635, 49458316741⟩

def k1m9 : Poly :=
  [s 208333718619 248064, s 152386415219 26045657, s 140984102541 30729749,
   s 131825661068 32965605, s 131125718342 33072732, s 98190260974 36507803,
   s 23238966 (-46477932), s 1876331519 (-46326741), s 114586726331 (-35602682),
   s 222690907232 (-19057843), s 231292968021 (-15086971), s 233031438864 (-14225969),
   s 231282138007 (-13146113), s 208758850993 0]
def k1m8 : Poly :=
  [s 124785900766 12059278, s 115635168782 30173943, s 108891468885 42617397,
   s 65057055105 68240856, s 59956375142 70181837, s 6630273448 64877600, s 583757552 64129615,
   s 60932921366 (-41701492), s 77320848628 (-33697460), s 83569381154 (-28561004),
   s 114226894395 (-272020)]
def k1m7 : Poly :=
  [s 57113243182 544040, s 41763269824 57122007, s 38635151219 67394920, s 36068238036 72406076,
   s 26883205387 80067054, s 50966516 (-101933033), s 558834970 (-101601447),
   s 53372198916 (-61387780), s 56105362567 (-59133482), s 57141538605 (-56318825),
   s 63421970189 (-33087977), s 63886377696 (-31244746), s 63398218355 (-28831385), s 57229909524 0]
def k1m6 : Poly :=
  [s 34201317658 26481833, s 31686169112 66175954, s 28528530184 112637650,
   s 28008331172 118266964, s 26640058623 122775561, s 16396005772 153940472,
   s 1755397008 142286247, s 98500876 140645804, s 16744385037 (-91457587),
   s 21229351040 (-73903553), s 22937417994 (-62638538), s 31314836651 (-596581)]
def k1m5 : Poly :=
  [s 15656970890 1193162, s 11421730093 125277076, s 10559247856 147807105, s 9879075165 158393661,
   s 7293034996 175598984, s 111777167 (-223554334), s 250687912 (-222827117),
   s 14690550175 (-134632552), s 15437666578 (-129688540), s 15719026969 (-123515577),
   s 17418477230 (-72566865), s 17519138157 (-69325659), s 17366385916 (-63231524), s 15689215229 0]
def k1m4 : Poly :=
  [s 9358450817 58682836, s 8654813466 145133730, s 7766876802 247031155, s 7621566884 259377079,
   s 7244300673 269265105, s 4405592392 337987584, s 344706871 312054947, s 107946642 (-308457211),
   s 4678120325 (-200580121), s 5890802048 (-162081506), s 6348248914 (-137375651),
   s 8585335461 (-1308391)]
def k1m3 : Poly :=
  [s 4291686438 2616782, s 3071092719 274751301, s 2823839894 324163013, s 2689413001 340457497,
   s 1830851397 385114746, s 245143988 (-490287976), s 282527717 (-488693081),
   s 4156501073 (-295269254), s 4356574483 (-284426298), s 4427784669 (-270888071),
   s 4814148820 (-167361041), s 4730548692 (-138676157), s 4301098439 0]
def k1m2 : Poly :=
  [s 2522963338 140384264, s 2303033890 318299902, s 2010726281 541776142, s 1964967518 568852596,
   s 1856798596 590538509, s 1010021672 747870441, s 204918374 (-684383011),
   s 325558415 (-676492640), s 1474934064 (-439902102), s 1770443511 (-355468902),
   s 1872144320 (-301285278), s 2354870446 (-2869496)]
def k1m1 : Poly :=
  [s 1175283101 5738992, s 710108202 602570556, s 663650947 657598954, s 132397608 844614040,
   s 280411272 (-986724145), s 843587385 (-802320484), s 1209318064 (-648326025),
   s 1274362360 (-606723846), s 1230319723 (-304137482), s 1179118746 0]
def k1p0 : Poly :=
  [s 482385439 688091201, s 389798143 873262091, s 330381761 943877445, s 3146616 1290358817,
   s 166754708 (-1432514621), s 433755109 (-1643740741), s 449030090 (-1635925804),
   s 471938723 (-1604640967), s 645179409 (-1296652050), s 716257311 (-1099005206),
   s 821870371 (-776230524), s 750476976 (-75265110), s 741824597 (-6956617)]
def k1p1 : Poly :=
  [s 535888384 20934253, s 323784743 2198010411, s 311894633 2310680642, s 297048958 2353435698,
   s 174519782 2612708188, s 1739154 (-2960341769), s 18816277 (-2926642794),
   s 255792938 (-2364913682), s 304420036 (-2213160462), s 422307020 (-1109409257), s 537637305 0]
def k1p2 : Poly :=
  [s 219951051 2509966026, s 177734451 3185418119, s 150642639 3443003362, s 1434748 4706871395,
   s 76034371 (-5225416376), s 197777305 (-5995910728), s 204742167 (-5967404001),
   s 215187710 (-5853285588), s 294179462 (-4729827364), s 326588523 (-4008866446),
   s 374744420 (-2831473849), s 342191505 (-274546263), s 338246320 (-25375811)]
def k1p3 : Poly :=
  [s 244346541 76362354, s 147634627 8017732891, s 142213149 8428722669, s 135444036 8584681266,
   s 79574976 9530435463, s 792994 (-10798506435), s 8579571 (-10675581911),
   s 116632719 (-8626549772), s 138804992 (-8072996078), s 192557373 (-4046817541), s 245143988 0]
def k1p4 : Poly :=
  [s 100290060 9155660528, s 81040753 11619522590, s 68687825 12559122177, s 654195 17169362532,
   s 34669039 (-19060870926), s 90179600 (-21871420811), s 93355336 (-21767436172),
   s 98118142 (-21351163823), s 134135645 (-17253099544), s 148913054 (-14623233899),
   s 170870475 (-10328431973), s 156027473 (-1001468690), s 154228606 (-92563927)]
def k1p5 : Poly :=
  [s 111413559 278548706, s 67316276 29246467798, s 64844270 30745644617, s 61757789 31314538361,
   s 36283432 34764387594, s 361578 (-39389959105), s 3911987 (-38941564508),
   s 53180480 (-31467263069), s 63290268 (-29448052589), s 87799492 (-14761668977), s 111777167 0]
def k1p6 : Poly :=
  [s 45728794 33397312487, s 36951776 42384798527, s 31319269 45812197450, s 298290 62629076722,
   s 15807881 (-69528775189), s 41118774 (-79780882340), s 42566800 (-79401575191),
   s 44738474 (-77883129016), s 61161208 (-62934526138), s 67899195 (-53341505026),
   s 77911018 (-37675257732), s 71143123 (-3653080263), s 70322902 (-337647556)]
def k1p7 : Poly :=
  [s 50800724 1016068492, s 30693890 106683010051, s 29566741 112151591652,
   s 28159412 114226758385, s 16543988 126810852402, s 164867 (-143683655482),
   s 1783731 (-142048036247), s 24248457 (-114783855798), s 28858170 (-107418335509),
   s 40033527 (-53846477829), s 50966516 0]
def k1p8 : Poly :=
  [s 20850746 121824141241, s 16848730 154607999797, s 14280502 167110201304,
   s 136010 228453516770, s 7207846 (-253621704804), s 18748737 (-291018550737),
   s 19408986 (-289634943365), s 20399194 (-284096072494), s 27887392 (-229567711595),
   s 30959681 (-194575028896), s 35524725 (-137428900034), s 32438800 (-13325424496),
   s 32064807 (-1231644719)]
def k1p9 : Poly :=
  [s 23163370 3706336297, s 13995351 389150057792, s 13481410 409097928077,
   s 12839717 416667561269, s 7543486 462570849071, s 75174 (-524118159093),
   s 813319 (-518151873370), s 11056456 (-418699698253), s 13158326 (-391832321294),
   s 18253902 (-196417029750), s 23238966 0]
def phase1 : Phase :=
  ⟨⟨false, false, true, false⟩,
   [k1m9, k1m8, k1m7, k1m6, k1m5, k1m4, k1m3, k1m2, k1m1, k1p0, k1p1, k1p2, k1p3, k1p4, k1p5, k1p6, k1p7, k1p8, k1p9],
   79133818875, 1380686, 2891634, 39568290124⟩

def k2m9 : Poly :=
  [s 95187202055 30940681, s 17886584 (-35773169), s 2870524050 (-35656800),
   s 91873463399 (-31422718), s 306878906527 0]
def k2m8 : Poly :=
  [s 160350449970 381860, s 117288888288 40093681, s 108512747869 47304192,
   s 101463671891 50745982, s 100924939459 50910889, s 87242316701 53765004,
   s 10231355020 49935039, s 923293550 49359329, s 93781743162 (-32096835),
   s 119011767285 (-25936286), s 128632494232 (-21982854), s 165097740977 (-5162722),
   s 160677666168 0]
def k2m7 : Poly :=
  [s 96045303998 18563587, s 93426227818 28932963, s 88328259091 37327140, s 82655612003 44423155,
   s 41413783675 61626069, s 39227946 (-78455892), s 821148684 (-78200677),
   s 52775668650 (-58424582), s 59486431428 (-51872572), s 64299759975 (-43965709),
   s 87918030830 (-418737), s 88097517817 0]
def k2m6 : Poly :=
  [s 43958963073 837475, s 32144384274 87931417, s 29736731642 103745143, s 27761028013 111459123,
   s 23886163734 117922955, s 2756948016 109514983, s 205754637 108252366,
   s 25740464641 (-70393143), s 32651204014 (-56882141), s 35284871709 (-48211676),
   s 45257449734 (-11352181), s 44048758908 0]
def k2m5 : Poly :=
  [s 26324095362 40765114, s 25620031675 62988206, s 24178814221 81863982, s 22616885503 97426601,
   s 11294194671 135155156, s 86032732 (-172065464), s 300146443 (-171505740),
   s 14386084911 (-128554873), s 16282940402 (-113764282), s 17606277097 (-96423352),
   s 24101967358 (-918354), s 24151373463 0]
def k2m4 : Poly :=
  [s 12050868885 1836707, s 8791085630 192846705, s 8127249666 227528563, s 7603733848 243825100,
   s 6480731783 258768111, s 650719818 240182681, s 47462115 (-237413573),
   s 7124126866 (-154382655), s 9005698210 (-124751013), s 9719382102 (-105735392),
   s 12400204262 (-25428143), s 12075686731 0]
def k2m3 : Poly :=
  [s 7203019317 90334097, s 7039661048 130475423, s 6549919224 179539915, s 6106794038 213671057,
   s 2966549804 296415401, s 188682605 (-377365210), s 246843458 (-376137650),
   s 3758488598 (-289551876), s 4409285845 (-249502026), s 4780389507 (-211470784),
   s 6606960277 (-2014086), s 6620945227 0]
def k2m2 : Poly :=
  [s 3303228378 4028173, s 2363760906 422941568, s 2173455169 499004052, s 2069989379 524087155,
   s 1627843478 570082735, s 52065240 (-526756420), s 240810404 (-520683354),
   s 2101164586 (-338584174), s 2588553747 (-273597566), s 2765960101 (-231893475),
   s 3380970231 (-67243532), s 3310472614 0]
def k2m1 : Poly :=
  [s 1936933168 207676792, s 1623349608 393757794, s 1469120737 468612475, s 528849356 650083156,
   s 376533409 (-820597863), s 796644163 (-677168348), s 1089078699 (-547195132),
   s 1209059944 (-463786950), s 1810289823 (-4417192), s 1815089969 0]
def k2p0 : Poly :=
  [s 904592763 8834383, s 546556603 927573899, s 526485806 975121428, s 501425942 993164325,
   s 294593682 1102578909, s 2935735 (-1249282416), s 31762339 (-1235061241),
   s 431784766 (-998008105), s 513868503 (-933967314), s 712864629 (-468177523), s 907544984 0]
def k2p1 : Poly :=
  [s 371282780 1059221085, s 300020121 1344266019, s 254288477 1452968574, s 2421890 1986328650,
   s 128347886 (-2205157818), s 333852952 (-2530311168), s 345609811 (-2518281155),
   s 363242144 (-2470122483), s 496582162 (-1996016210), s 551289454 (-1691766272),
   s 632577792 (-1194899362), s 577627671 (-115860210), s 570968102 (-10708748)]
def k2p2 : Poly :=
  [s 412462966 32225383, s 249210879 3383532544, s 240059291 3556972756, s 228632861 3622788242,
   s 134324515 4021902324, s 1338594 (-4557036066), s 14482526 (-4505161162),
   s 196878897 (-3640457009), s 234306238 (-3406853949), s 325041578 (-1707781867), s 413809077 0]
def k2p3 : Poly :=
  [s 169292087 3863744999, s 136798783 4903509928, s 115946737 5300026727, s 1104298 7245576484,
   s 58522190 (-8043804648), s 152225382 (-9229873969), s 157586102 (-9185991812),
   s 165625835 (-9010322323), s 226424265 (-7280914017), s 251368895 (-6171094556),
   s 288433562 (-4358661755), s 263378210 (-422625940), s 260341677 (-39062546)]
def k2p4 : Poly :=
  [s 188068825 117549266, s 113631529 12342189113, s 109458721 12974850942,
   s 104248665 13214927597, s 61247326 14670785171, s 610352 (-16622804770),
   s 6603530 (-16433579495), s 89769957 (-13279378362), s 106835528 (-12427259133),
   s 148207701 (-6229515010), s 188682605 0]
def k2p5 : Poly :=
  [s 77191328 14093871076, s 62375507 17886645408, s 52867696 19333028813, s 503522 26429855195,
   s 26684092 (-29341570342), s 69409501 (-33668022553), s 71853804 (-33507952605),
   s 75519644 (-32867158990), s 103241622 (-26558756725), s 114615509 (-22510442872),
   s 131515713 (-15899190255), s 120091341 (-1541622317), s 118706787 (-142489343)]
def k2p6 : Poly :=
  [s 85752870 428787147, s 51812041 45020885745, s 49909385 47328660782, s 47533780 48204393893,
   s 27926659 53514958890, s 278299 (-60635385463), s 3010981 (-59945144096),
   s 40931991 (-48439492425), s 48713300 (-45331197606), s 67577578 (-22723544498), s 86032732 0]
def k2p7 : Poly :=
  [s 35196572 51410536140, s 28441070 65245525888, s 24105838 70521531742, s 229588 96408787787,
   s 12167022 (-107029917780), s 31648328 (-122811616545), s 32762846 (-122227725733),
   s 34434342 (-119890288192), s 47074603 (-96878984849), s 52260702 (-82111857741),
   s 59966610 (-57995840233), s 54757492 (-5623411014), s 54126183 (-519761639)]
def k2p8 : Poly :=
  [s 39100338 1564096691, s 23624496 164223715482, s 22756951 172641839310,
   s 21673757 175836271028, s 12733589 195207740528, s 126895 (-221181083529),
   s 1372903 (-218663274294), s 18663570 (-176693845321), s 22211578 (-165355647161),
   s 30813035 (-82889193419), s 39227946 0]
def k2p9 : Poly :=
  [s 16048417 187531389490, s 12968143 237997598283, s 10991427 257243005610,
   s 104684 351672542055, s 5547740 (-390415481056), s 14430541 (-447982744892),
   s 14938723 (-445852873010), s 15700867 (-437326548589), s 21464389 (-353387690643),
   s 23829070 (-299521303064), s 27342697 (-211552753971), s 24967519 (-20512645079),
   s 24679665 (-1895946428)]
def phase2 : Phase :=
  ⟨⟨true, true, true, false⟩,
   [k2m9, k2m8, k2m7, k2m6, k2m5, k2m4, k2m3, k2m2, k2m1, k2p0, k2p1, k2p2, k2p3, k2p4, k2p5, k2p6, k2p7, k2p8, k2p9],
   69425220814, 1713029, 1967082, 51407808339⟩

def cert : Cert :=
  { A := 1299237, B := 1000000, D := 9, T := 1073741824, E := 1000000, up := 1480929, down := 523588,
    phases := [phase0, phase1, phase2] }

end Three

theorem Three.valid : Three.cert.Valid := .of_check (by decide +kernel)

theorem Three.describes : Three.cert.Describes periodThree := fun k => by
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  show periodThree k = (Three.cert.phases.getD (k % 3) default).kind
  unfold periodThree
  rcases h with h | h | h <;> rw [h] <;> rfl

theorem Three.start_ok : Three.cert.checkStart 0 65537 65536 65536 = true := by decide +kernel

/-- rule of period three, odd `f ≤ 2^b` and `0 ≤ g ≤ f (1 + 2^-16)`: `g = 0` after `n` steps whenever
`188 b + 1 ≤ 71 n`. -/
theorem periodThree_zero {b n : Nat} (h : 188 * b + 1 ≤ 71 * n) {f g : Int} (hi : Input b f g) :
    (run periodThree (start f g) n).g = 0 :=
  g_zero_of_lt_one hi.odd <|
    Cert.input_bound Three.valid Three.describes Three.start_ok (X := 71) (Y := 188) (Z := 0) (W := 1)
      (u := 1001) (d := 1000) (by decide +kernel) (by omega) hi

/-- rule of period three, coprime inputs of `b` bits: `f = ±1` whenever `188 b ≤ 71 n + 196`. -/
theorem periodThree_unit {b n : Nat} (h : 188 * b ≤ 71 * n + 196) {f g : Int} (hi : Input b f g)
    (hc : Int.gcd f g = 1) :
    (run periodThree (start f g) n).f = 1 ∨ (run periodThree (start f g) n).f = -1 :=
  unit_of_lt_three hi.odd hc <| or_zero <|
    Cert.input_bound Three.valid Three.describes Three.start_ok (X := 71) (Y := 188) (Z := 196) (W := 0)
      (u := 4850) (d := 10000) (by decide +kernel) (by omega) hi

end VG.Proof.Divstep.Periodic
