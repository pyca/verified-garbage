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

/-- The same map with `δ` starting at `1` (Bernstein and Yang), with `y = δ - 1`. -/
def oneKind : Kind := ⟨false, true, true, true⟩

/-- All steps are the original divsteps. -/
def oneDelta : Rule := fun _ => oneKind

/-- A step whose sign is public: `g` odd always becomes `(g ± f)/2` with the given sign, exchange or not. -/
def publicKind (add inc : Bool) : Kind := ⟨add, add, inc, false⟩

/-- The rule of period three with public signs `-, -, +` and increments `0, 1, 1`.  It needs about 15%
more steps than the half-delta rule, but a step has fewer instructions and a shorter dependency chain. -/
def periodThree : Rule := fun k =>
  match k % 3 with
  | 0 => publicKind false false
  | 1 => publicKind false true
  | _ => publicKind true true

/-- A rule of period 50 for passes of 50 steps: sixteen periods of `periodThree`, then `(-, 0)` and `(+, 1)`. -/
def periodFifty : Rule := fun k =>
  if k % 50 = 49 then publicKind true true else periodThree (k % 50)

/-- Always subtract, always increment: the cheapest step, and a slow rule. -/
def alwaysSubtract : Rule := fun _ => publicKind false true

/-! ## The textbook forms, for comparison with the literature -/

/-- The divstep of Bernstein and Yang on `(δ, f, g)` with an integer `δ`. -/
def divstep (δ f g : Int) : Int × Int × Int :=
  if 0 < δ ∧ g % 2 = 1 then (1 - δ, g, (g - f) / 2) else (1 + δ, f, (g + g % 2 * f) / 2)

/-- The same map on `(2δ, f, g)`, which also covers half-integer `δ`. -/
def divstepDoubled (d f g : Int) : Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then (2 - d, g, (g - f) / 2) else (2 + d, f, (g + g % 2 * f) / 2)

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

/-- STATUS: under every rule the greatest common divisor of `f` and `g` is kept. -/
theorem run_gcd (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) :
    Int.gcd (run r s n).f (run r s n).g = Int.gcd s.f s.g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih]; exact step_gcd _ _ (run_odd r s hf n)

theorem run_add (r : Rule) (s : State) (m n : Nat) :
    run r s (m + n) = run (r.drop m) (run r s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => show step _ (run r s (m + n)) = _; rw [ih]; rfl

theorem run_congr {r r' : Rule} (s : State) (n : Nat) (h : ∀ k < n, r k = r' k) :
    run r s n = run r' s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show step _ _ = step _ _
    rw [ih fun k hk => h k (by omega), h n (by omega)]

theorem run_append (r r' : Rule) (s : State) (m n : Nat) :
    run (r.append m r') s (m + n) = run r' (run r s m) n := by
  rw [run_add, run_congr (r := r.append m r') (r' := r) s m (fun k hk => by simp [Rule.append, hk])]
  exact run_congr _ _ fun k _ => by simp [Rule.append, Rule.drop]

theorem halfDelta_drop (m : Nat) : halfDelta.drop m = halfDelta := rfl

theorem step_of_g_zero (k : Kind) (s : State) (hg : s.g = 0) :
    (step k s).g = 0 ∧ (step k s).f = s.f := by
  simp [step, hg]

/-- STATUS: once `g = 0`, further steps leave `f` and `g` unchanged. -/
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

/-- STATUS: the half-delta kind is the divstep of the literature with `δ = y + 1/2`, written on `2δ`. -/
theorem halfKind_eq (y f g : Int) :
    divstepDoubled (2 * y + 1) f g =
      (2 * (step halfKind ⟨y, f, g⟩).y + 1, (step halfKind ⟨y, f, g⟩).f, (step halfKind ⟨y, f, g⟩).g) := by
  unfold divstepDoubled step halfKind
  rcases Int.emod_two_eq_zero_or_one g with h | h <;> by_cases hy : 0 ≤ y <;>
    simp [h, hy, sign, bit, show (0 < 2 * y + 1) = (0 ≤ y) from propext (by omega), sub_eq_add_neg] <;>
    ring

/-- STATUS: the kind `oneKind` is the divstep of Bernstein and Yang with `δ = y + 1`. -/
theorem oneKind_eq (y f g : Int) :
    divstep (y + 1) f g =
      ((step oneKind ⟨y, f, g⟩).y + 1, (step oneKind ⟨y, f, g⟩).f, (step oneKind ⟨y, f, g⟩).g) := by
  unfold divstep step oneKind
  rcases Int.emod_two_eq_zero_or_one g with h | h <;> by_cases hy : 0 ≤ y <;>
    simp [h, hy, sign, bit, show (0 < y + 1) = (0 ≤ y) from propext (by omega), sub_eq_add_neg] <;>
    ring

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

/-- STATUS: The matrix of `m + n` steps is the product of the matrices of the two groups. -/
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

theorem State.low_odd (s : State) (ho : s.f % 2 = 1) {N : Nat} (hN : 0 < N) :
    (s.low N).f % 2 = 1 := by
  rw [← ho]; exact (State.Cong.parity ((s.cong_low N).mono (by omega : 0 + 1 ≤ _))).1.symm

/-- The upper field of a packed number: add half the field's unit and shift. -/
theorem field_high {x v P h : Int} (h1 : 0 ≤ x + h) (h2 : x + h < P) :
    (x + P * v + h) / P = v := by
  have hP : 0 < P := by omega
  rw [show x + P * v + h = (x + h) + P * v by ring, Int.add_mul_ediv_left _ _ hP.ne',
    Int.ediv_eq_zero_of_lt h1 h2, zero_add]

/-- The lower field of a packed number: sign extension of the low `k` bits. -/
theorem field_low {x v : Int} {k : Nat} (h1 : -2 ^ k ≤ 2 * x) (h2 : 2 * x < 2 ^ k) :
    Int.bmod (x + 2 ^ k * v) (2 ^ k) = x := by
  have : Int.bmod (x + 2 ^ k * v) (2 ^ k) = Int.bmod x (2 ^ k) := by
    have := Int.add_mul_bmod_self_left x (2 ^ k) v
    simpa using this
  rw [this]; apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

/-- A number is determined by its residue and its size. -/
theorem bmod_eq_of_dvd {x z : Int} {k : Nat} (h : (2 : Int) ^ k ∣ z - x) (h1 : -2 ^ k ≤ 2 * x)
    (h2 : 2 * x < 2 ^ k) : Int.bmod z (2 ^ k) = x := by
  obtain ⟨v, hv⟩ := h
  rw [show z = x + 2 ^ k * v by linear_combination hv]; exact field_low h1 h2

/-- The first column modulo `2^k` from the second column, the results and `w = -1/f` modulo `2^k`. -/
theorem first_column_dvd (r : Rule) (s : State) (ho : s.f % 2 = 1) (N k : Nat) {w : Int}
    (hw : (2 : Int) ^ k ∣ w * s.f + 1) :
    (2 : Int) ^ k ∣ w * ((mat r s N).v * s.g - 2 ^ N * (run r s N).f) - (mat r s N).u ∧
    (2 : Int) ^ k ∣ w * ((mat r s N).r * s.g - 2 ^ N * (run r s N).g) - (mat r s N).q := by
  obtain ⟨a1, a2⟩ := mat_spec r s ho N
  constructor
  · rw [show w * ((mat r s N).v * s.g - 2 ^ N * (run r s N).f) - (mat r s N).u =
      -(mat r s N).u * (w * s.f + 1) by linear_combination (-w) * a1]
    exact hw.mul_left _
  · rw [show w * ((mat r s N).r * s.g - 2 ^ N * (run r s N).g) - (mat r s N).q =
      -(mat r s N).q * (w * s.f + 1) by linear_combination (-w) * a2]
    exact hw.mul_left _

/-- STATUS: Recovery of the first column: for odd `f0`, with `w f0 = -1` modulo `2^k` and `k ≥ N + 2`, `u` is
the signed residue of `w (v g0 - 2^N f')` modulo `2^k`, and `q` that of `w (r g0 - 2^N g')`. -/
theorem first_column (r : Rule) (s : State) (ho : s.f % 2 = 1) {N k : Nat} (hk : N + 2 ≤ k)
    {w : Int} (hw : (2 : Int) ^ k ∣ w * s.f + 1) :
    Int.bmod (w * ((mat r s N).v * s.g - 2 ^ N * (run r s N).f)) (2 ^ k) = (mat r s N).u ∧
    Int.bmod (w * ((mat r s N).r * s.g - 2 ^ N * (run r s N).g)) (2 ^ k) = (mat r s N).q := by
  obtain ⟨d1, d2⟩ := first_column_dvd r s ho N k hw
  obtain ⟨n1, n2⟩ := mat_rowsLe r s N
  have hp : (2 : Int) ^ (N + 2) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hq : (0 : Int) < 2 ^ N := by positivity
  rw [pow_add] at hp
  have := abs_nonneg (mat r s N).v; have := abs_nonneg (mat r s N).r
  have := abs_le.1 (le_refl |(mat r s N).u|); have := abs_le.1 (le_refl |(mat r s N).q|)
  exact ⟨bmod_eq_of_dvd d1 (by omega) (by omega), bmod_eq_of_dvd d2 (by omega) (by omega)⟩

/-- STATUS: The hand-over of two inner batches: if `f0` is odd, `f = f0 + 2^N F`, `g = g0 + 2^N G`, `w f0 = -1` and
`γ = G + w g0 F` modulo `2^j` for some `j ≤ N`, then the long numbers after the inner batch are
`f' + v γ` and `g' + r γ` modulo `2^j`; the first column is not needed. -/
theorem joint (r : Rule) (s : State) (ho : s.f % 2 = 1) {N j : Nat} (hj : j ≤ N) (F G : Int)
    {w γ : Int} (hw : (2 : Int) ^ j ∣ w * s.f + 1) (hγ : (2 : Int) ^ j ∣ γ - (G + w * s.g * F)) :
    State.Cong j (run r ⟨s.y, s.f + F * 2 ^ N, s.g + G * 2 ^ N⟩ N)
      ⟨(run r s N).y, (run r s N).f + (mat r s N).v * γ, (run r s N).g + (mat r s N).r * γ⟩ := by
  rw [run_split r s ho]
  obtain ⟨d1, d2⟩ := first_column_dvd r s ho N j hw
  have hN : (2 : Int) ^ j ∣ 2 ^ N := pow_dvd_pow 2 hj
  refine ⟨rfl, ?_, ?_⟩
  · have := ((d1.mul_left (-F)).sub (hN.mul_left (w * F * (run r s N).f))).sub
      (hγ.mul_left (mat r s N).v)
    convert this using 1; ring
  · have := ((d2.mul_left (-F)).sub (hN.mul_left (w * F * (run r s N).g))).sub
      (hγ.mul_left (mat r s N).r)
    convert this using 1; ring

/-! ## `-1/f` modulo a power of two -/

/-- One Newton step `w ↦ w (f w + 2)` doubles the number of correct bits of `-1/f`. -/
theorem newton_neg_inv {f w : Int} {k : Nat} (h : (2 : Int) ^ k ∣ w * f + 1) :
    (2 : Int) ^ (2 * k) ∣ w * (f * w + 2) * f + 1 := by
  rw [show w * (f * w + 2) * f + 1 = (w * f + 1) * (w * f + 1) by ring, two_mul, pow_add]
  exact mul_dvd_mul h h

/-- The form with two independent multiplications a round: keep `e = 1 + f w`, then `w ↦ w + w e` and
`e ↦ e^2`. -/
theorem newton_neg_inv_error {f w e : Int} (h : e = 1 + f * w) : e ^ 2 = 1 + f * (w + w * e) := by
  subst h; ring

/-- `-f` is `-1/f` modulo 8. -/
theorem neg_inv_start_three {f : Int} (ho : f % 2 = 1) : (2 : Int) ^ 3 ∣ -f * f + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, f = 2 * a + 1 := ⟨f / 2, by omega⟩
  obtain ⟨b, hb⟩ := Int.even_mul_succ_self a
  exact ⟨-b, by linear_combination (-4) * hb⟩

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

/-- The inverse of `x` modulo `M` by `b` blocks of `N` steps, dividing the cofactors by `2^(N+j)` in
each block.  The surplus `2^(j b)` is put into `e` at the start. -/
def inverse (r : Rule) (M w : Int) (N j b : Nat) (x : Int) : Int :=
  let s := blocks r M w N (N + j) ⟨0, M, x, 0, 2 ^ (j * b) % M⟩ b
  (if s.f < 0 then -s.d else s.d) % M

/-- The update that keeps `d, e` in `(-2M, M)` (libsecp256k1): `M` is added to a negative input, and
a multiple of `M` is subtracted that makes the division exact; `w = 1/M` modulo `2^N`. -/
def signedUpdate (M w : Int) (N : Nat) (u v d e : Int) : Int :=
  let m := (if d < 0 then u else 0) + (if e < 0 then v else 0)
  let a := u * d + v * e
  (a + (m - (w * a + m) % 2 ^ N) * M) / 2 ^ N

/-- The end of that form: from `(-2M, M)` to `[0, M)` with the sign of `f`. -/
def signedFinish (M f d : Int) : Int :=
  let d := if d < 0 then d + M else d
  let d := if f < 0 then -d else d
  if d < 0 then d + M else d

/-- The end for `M = 2^n - δ`: add `c M`, fold the bits from `n` on, subtract `M` once if needed. -/
def foldFinish (n : Nat) (δ c d : Int) : Int :=
  let a := d + c * (2 ^ n - δ)
  let b := a % 2 ^ n + a / 2 ^ n * δ
  if b < 2 ^ n - δ then b else b - (2 ^ n - δ)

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

/-- At the end `f = ±1` and `c = 1`, so `f d` is the inverse. -/
theorem Tracks.final {M x c f d : Int} (h : Tracks M x c f d) (hc : M ∣ c - 1)
    (hf : f = 1 ∨ f = -1) : M ∣ f * d * x - 1 := by
  have := (h.mul_left f).add (hc.mul_left (f * f))
  rcases hf with rfl | rfl <;> (convert this using 1; ring)

/-! ## Montgomery division -/

theorem montDiv_exact {M w : Int} {k : Nat} (hw : (2 : Int) ^ k ∣ w * M + 1) (a : Int) :
    2 ^ k * montDiv M w k a = a + a * w % 2 ^ k * M := by
  apply Int.mul_ediv_cancel'
  have h1 : (2 : Int) ^ k ∣ a * w - a * w % 2 ^ k := Int.dvd_self_sub_emod
  have := (hw.mul_left a).sub (h1.mul_left M)
  convert this using 1; ring

theorem montDiv_dvd {M w : Int} {k : Nat} (hw : (2 : Int) ^ k ∣ w * M + 1) (a : Int) :
    M ∣ 2 ^ k * montDiv M w k a - a := by
  rw [montDiv_exact hw]; simp

/-- The quotient lies between `a / 2^k` and `a / 2^k + M`. -/
theorem montDiv_bounds {M w : Int} {k : Nat} (hM : 0 < M) (hw : (2 : Int) ^ k ∣ w * M + 1)
    (a : Int) : a ≤ 2 ^ k * montDiv M w k a ∧ 2 ^ k * montDiv M w k a < a + 2 ^ k * M := by
  have hp : (0 : Int) < 2 ^ k := by positivity
  have h0 := Int.emod_nonneg (a * w) hp.ne'
  have h1 := Int.emod_lt_of_pos (a * w) hp
  rw [montDiv_exact hw]
  constructor <;> nlinarith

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

theorem montDiv_size {M w u v d e B : Int} {N j : Nat} (hM : 0 ≤ M)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1) (h : |u| + |v| ≤ 2 ^ N) (hd : |d| ≤ B) (he : |e| ≤ B) :
    2 ^ j * |montDiv M w (N + j) (u * d + v * e)| ≤ B + 2 ^ j * M := by
  have hp : (0 : Int) < 2 ^ (N + j) := by positivity
  refine update_size hM h hd he ?_ (montDiv_exact hw _)
  rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne')]; exact (Int.emod_lt_of_pos _ hp).le

/-- For `M = 2^n - 1` and `k ≤ n` the Montgomery division needs no product: the low `k` bits are
moved to the top. -/
theorem montDiv_mersenne {n k : Nat} (hk : k ≤ n) (a : Int) :
    montDiv (2 ^ n - 1) 1 k a = a / 2 ^ k + a % 2 ^ k * 2 ^ (n - k) := by
  have hp : (2 : Int) ^ k ≠ 0 := by positivity
  have e : (2 : Int) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
  apply mul_left_cancel₀ hp
  rw [montDiv_exact (by simpa using pow_dvd_pow 2 hk), mul_one, e]
  linear_combination -Int.mul_ediv_add_emod a (2 ^ k)

/-! ## Blocks -/

theorem block_state (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) :
    (block r M w N k s).state = run r s.state N := by
  obtain ⟨h1, h2⟩ := mat_low r s.state ho N
  obtain ⟨a1, a2⟩ := mat_spec r s.state ho N
  have hp : (2 : Int) ^ N ≠ 0 := by positivity
  simp only [block, runMat_eq, h1, h2, Long.state] at *
  rw [← a1, ← a2, Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp]

theorem block_de (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) :
    (block r M w N k s).d =
      montDiv M w k ((mat r s.state N).u * s.d + (mat r s.state N).v * s.e) ∧
    (block r M w N k s).e =
      montDiv M w k ((mat r s.state N).q * s.d + (mat r s.state N).r * s.e) := by
  simp only [block, runMat_eq, (mat_low r s.state ho N).1, and_self]

/-- `b` blocks of `N` steps are `N b` steps. -/
theorem blocks_state (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) (b : Nat) :
    (blocks r M w N k s b).state = run r s.state (N * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have : (blocks r M w N k s b).f % 2 = 1 := by
      have := run_odd r s.state ho (N * b); rwa [← ih] at this
    rw [blocks, block_state _ _ _ _ _ _ this, ih, Nat.mul_succ, run_add]

theorem blocks_odd (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1) (b : Nat) :
    (blocks r M w N k s b).f % 2 = 1 := by
  have := run_odd r s.state ho (N * b); rwa [← blocks_state r M w N k s ho] at this

theorem blocks_tracks (r : Rule) {M w x : Int} (N j : Nat) (hM : M % 2 = 1)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1) (s : Long) (ho : s.f % 2 = 1) (b i : Nat)
    (hd : Tracks M x (2 ^ (j * (b + i))) s.f s.d) (he : Tracks M x (2 ^ (j * (b + i))) s.g s.e) :
    Tracks M x (2 ^ (j * i)) (blocks r M w N (N + j) s b).f (blocks r M w N (N + j) s b).d ∧
    Tracks M x (2 ^ (j * i)) (blocks r M w N (N + j) s b).g (blocks r M w N (N + j) s b).e := by
  induction b generalizing i with
  | zero => rw [Nat.zero_add] at hd he; exact ⟨hd, he⟩
  | succ b ih =>
    rw [show b + 1 + i = b + (i + 1) by ring] at hd he
    obtain ⟨h1, h2⟩ := ih (i + 1) hd he
    have ho' := blocks_odd r M w N (N + j) s ho b
    set t := blocks r M w N (N + j) s b
    obtain ⟨a1, a2⟩ := mat_spec (r.drop (N * b)) t.state ho' N
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N (N + j) t ho'
    rw [← block_state _ M w N (N + j) t ho'] at a1 a2
    have hc : M ∣ 2 ^ (N + j) * 2 ^ (j * i) - 1 * 2 ^ N * 2 ^ (j * (i + 1)) := by
      rw [show (2 : Int) ^ (N + j) * 2 ^ (j * i) - 1 * 2 ^ N * 2 ^ (j * (i + 1)) = 0 by ring]; simp
    exact ⟨h1.update hM h2 a1 (by rw [one_mul]; exact e1 ▸ montDiv_dvd hw _) hc,
      h1.update hM h2 a2 (by rw [one_mul]; exact e2 ▸ montDiv_dvd hw _) hc⟩

theorem blocks_zero (r : Rule) (M w : Int) (N k : Nat) (s : Long) (ho : s.f % 2 = 1)
    (hg : s.g = 0) (hd : s.d = 0) (b : Nat) : (blocks r M w N k s b).d = 0 := by
  induction b with
  | zero => exact hd
  | succ b ih =>
    have h0 : (blocks r M w N k s b).state.g = 0 := by
      rw [blocks_state _ _ _ _ _ _ ho]; exact (run_of_g_zero r s.state (Nat.zero_le _) hg).1
    rw [blocks, (block_de _ _ _ _ _ _ (blocks_odd r M w N k s ho b)).1, mat_of_g_zero _ _ h0, ih]
    simp [montDiv]

/-- With division by exactly `2^N`, `|d|` and `|e|` grow by at most `M` in each block. -/
theorem blocks_size (r : Rule) {M w B : Int} (N : Nat) (hM : 0 ≤ M)
    (hw : (2 : Int) ^ N ∣ w * M + 1) (s : Long) (ho : s.f % 2 = 1) (hd : |s.d| ≤ B)
    (he : |s.e| ≤ B) (b : Nat) :
    |(blocks r M w N N s b).d| ≤ B + b * M ∧ |(blocks r M w N N s b).e| ≤ B + b * M := by
  induction b with
  | zero => simpa [blocks] using ⟨hd, he⟩
  | succ b ih =>
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N N _ (blocks_odd r M w N N s ho b)
    obtain ⟨n1, n2⟩ := mat_rowsLe (r.drop (N * b)) (blocks r M w N N s b).state N
    have a1 := montDiv_size (j := 0) hM hw n1 ih.1 ih.2
    have a2 := montDiv_size (j := 0) hM hw n2 ih.1 ih.2
    simp only [pow_zero, one_mul, add_zero] at a1 a2
    rw [blocks, e1, e2]; push_cast; constructor <;> linarith

/-- With division by `2^(N+j)`, a bound `B` with `B + 2^j M ≤ 2^j B` is kept. -/
theorem blocks_size_kept (r : Rule) {M w B : Int} (N j : Nat) (hM : 0 ≤ M)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1) (hB : B + 2 ^ j * M ≤ 2 ^ j * B) (s : Long)
    (ho : s.f % 2 = 1) (hd : |s.d| ≤ B) (he : |s.e| ≤ B) (b : Nat) :
    |(blocks r M w N (N + j) s b).d| ≤ B ∧ |(blocks r M w N (N + j) s b).e| ≤ B := by
  induction b with
  | zero => exact ⟨hd, he⟩
  | succ b ih =>
    obtain ⟨e1, e2⟩ := block_de (r.drop (N * b)) M w N (N + j) _ (blocks_odd r M w N _ s ho b)
    obtain ⟨n1, n2⟩ := mat_rowsLe (r.drop (N * b)) (blocks r M w N (N + j) s b).state N
    have a1 := montDiv_size hM hw n1 ih.1 ih.2
    have a2 := montDiv_size hM hw n2 ih.1 ih.2
    have hp : (0 : Int) < 2 ^ j := by positivity
    rw [blocks, e1, e2]
    exact ⟨le_of_mul_le_mul_left (a1.trans hB) hp, le_of_mul_le_mul_left (a2.trans hB) hp⟩

/-- STATUS: The block algorithm, for every rule, odd `M > 0`, block length `N` and divisor `2^(N+j)`,
with `w = -1/M` modulo `2^(N+j)`: if `N b` steps from `(M, x)` end with `f = ±1`, the result lies in
`[0, M)` and its product with `x` is 1 modulo `M`. -/
theorem inverse_mul (r : Rule) {M w x : Int} (N j b : Nat) (hM : M % 2 = 1) (h0 : 0 < M)
    (hw : (2 : Int) ^ (N + j) ∣ w * M + 1)
    (hf : (run r (start M x) (N * b)).f = 1 ∨ (run r (start M x) (N * b)).f = -1) :
    0 ≤ inverse r M w N j b x ∧ inverse r M w N j b x < M ∧ M ∣ inverse r M w N j b x * x - 1 := by
  refine ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0, ?_⟩
  set s : Long := ⟨0, M, x, 0, 2 ^ (j * b) % M⟩ with hs
  have h1 := (blocks_tracks r (x := x) N j hM hw s hM b 0 (by simp [Tracks, hs]) (by
    have : M ∣ 2 ^ (j * b) - 2 ^ (j * b) % M := Int.dvd_self_sub_emod
    unfold Tracks; convert this.mul_left (-x) using 1; simp only [hs, add_zero]; ring)).1
  have h2 : (blocks r M w N (N + j) s b).f = (run r (start M x) (N * b)).f :=
    congrArg State.f (blocks_state r M w N (N + j) s hM b)
  have h3 := h1.final (by simp) (h2 ▸ hf)
  have h4 : M ∣ _ - _ % M := Int.dvd_self_sub_emod
    (x := (blocks r M w N (N + j) s b).f * (blocks r M w N (N + j) s b).d)
  have h5 : inverse r M w N j b x =
      (blocks r M w N (N + j) s b).f * (blocks r M w N (N + j) s b).d % M := by
    simp only [inverse, ← hs, h2]; rcases hf with hf | hf <;> simp [hf]
  convert h3.sub (h4.mul_left x) using 1
  rw [h5]; ring

/-- STATUS: The block algorithm returns 0 for `x = 0` and odd `M`. -/
theorem inverse_zero (r : Rule) {M : Int} (w : Int) (N j b : Nat) (hM : M % 2 = 1) :
    inverse r M w N j b 0 = 0 := by
  simp [inverse, blocks_zero r M w N (N + j) ⟨0, M, 0, 0, _⟩ hM rfl rfl b]

/-! ## Other forms of the update and of the end -/

/-- STATUS: For `|u| + |v| ≤ 2^N` and `w = 1/M` modulo `2^N`, the update with sign corrections keeps
`d, e` in `(-2M, M)` and is `(u d + v e) / 2^N` modulo `M`. -/
theorem signedUpdate_spec {M w u v d e : Int} {N : Nat} (hw : (2 : Int) ^ N ∣ w * M - 1)
    (h : |u| + |v| ≤ 2 ^ N) (hd : -2 * M < d ∧ d < M) (he : -2 * M < e ∧ e < M) :
    M ∣ 2 ^ N * signedUpdate M w N u v d e - (u * d + v * e) ∧
    -2 * M < signedUpdate M w N u v d e ∧ signedUpdate M w N u v d e < M := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have hM : 0 < M := by omega
  set m := (if d < 0 then u else 0) + (if e < 0 then v else 0) with hm
  set t := (w * (u * d + v * e) + m) % 2 ^ N with ht
  have t0 : 0 ≤ t := Int.emod_nonneg _ hp.ne'
  have t1 : t < 2 ^ N := Int.emod_lt_of_pos _ hp
  have ex : 2 ^ N * signedUpdate M w N u v d e = u * d + v * e + (m - t) * M := by
    apply Int.mul_ediv_cancel'
    have h1 : (2 : Int) ^ N ∣ w * (u * d + v * e) + m - t := Int.dvd_self_sub_emod
    convert (h1.mul_left M).sub (hw.mul_left (u * d + v * e)) using 1; ring
  have hb : |u * d + v * e + m * M| ≤ 2 ^ N * (M - 1) := by
    have := abs_row_le (d := if d < 0 then d + M else d) (e := if e < 0 then e + M else e)
      (B := M - 1) h (by rw [abs_le]; split_ifs <;> omega) (by rw [abs_le]; split_ifs <;> omega)
    convert this using 2
    rw [hm]; split_ifs <;> ring
  rw [abs_le] at hb
  refine ⟨by rw [ex]; simp, ?_, ?_⟩ <;> apply lt_of_mul_lt_mul_left _ hp.le <;> rw [ex] <;>
    nlinarith

/-- The end of the form with sign corrections. -/
theorem signedFinish_spec {M f d : Int} (hd : -2 * M < d ∧ d < M) (hf : f = 1 ∨ f = -1) :
    signedFinish M f d = f * d % M := by
  have hM : 0 < M := by omega
  have key : ∀ a c : Int, 0 ≤ a → a < M → a = f * d + c * M → a = f * d % M := by
    intro a c h0 h1 h; rw [← Int.add_mul_emod_self_right _ c, ← h, Int.emod_eq_of_lt h0 h1]
  unfold signedFinish
  rcases hf with rfl | rfl <;> simp only [] <;> split_ifs <;>
    first
      | omega
      | exact key _ 0 (by omega) (by omega) (by omega)
      | exact key _ 1 (by omega) (by omega) (by omega)
      | exact key _ (-1) (by omega) (by omega) (by omega)
      | exact key _ 2 (by omega) (by omega) (by omega)

/-- STATUS: The end for `M = 2^n - δ`, `δ > 0`: if `c ≥ 0`, `|d| ≤ c M` and `(2 c + 1) δ < 2^n`, adding
`c M`, one fold and one conditional subtraction give `d mod M`. -/
theorem foldFinish_spec {n : Nat} {δ c d : Int} (hδ : 0 < δ) (hc : (2 * c + 1) * δ < 2 ^ n)
    (hd : |d| ≤ c * (2 ^ n - δ)) (h0 : 0 ≤ c) : foldFinish n δ c d = d % (2 ^ n - δ) := by
  have hp : (0 : Int) < 2 ^ n := by positivity
  rw [abs_le] at hd
  set P : Int := 2 ^ n
  set a := d + c * (P - δ) with ha
  have hM : 0 < P - δ := by nlinarith
  have a0 : 0 ≤ a := by omega
  have l0 := Int.emod_nonneg a hp.ne'
  have l1 := Int.emod_lt_of_pos a hp
  have q0 : 0 ≤ a / P := Int.ediv_nonneg a0 hp.le
  have e := Int.mul_ediv_add_emod a P
  have q1 : a / P * δ ≤ (2 * c - 1) * δ ∨ a / P = 0 := by
    rcases eq_or_lt_of_le h0 with rfl | hc0
    · right; have : a = 0 := by omega
      simp [this]
    · left
      have : a / P < 2 * c := by
        rw [Int.ediv_lt_iff_lt_mul hp]; nlinarith
      exact mul_le_mul_of_nonneg_right (by omega) hδ.le
  have key : ∀ b k : Int, 0 ≤ b → b < P - δ → b = d + k * (P - δ) → b = d % (P - δ) := by
    intro b k h0 h1 h; rw [← Int.add_mul_emod_self_right _ k, ← h, Int.emod_eq_of_lt h0 h1]
  have b0 : 0 ≤ a / P * δ := by positivity
  show (if a % P + a / P * δ < P - δ then a % P + a / P * δ
    else a % P + a / P * δ - (P - δ)) = _
  split_ifs with h
  · exact key _ (c - a / P) (by omega) h (by linear_combination e + ha)
  · refine key _ (c - a / P - 1) (by omega) ?_ (by linear_combination e + ha)
    rcases q1 with q1 | q1
    · nlinarith
    · rw [q1]; nlinarith

end VG.Proof.Divstep52
