module

public import VerifiedGarbage.Proof.Ed448.HComb
public import VerifiedGarbage.Impl.Ed448.HComb52
public import VerifiedGarbage.Proof.Ed448.HCombFacts
public import VerifiedGarbage.Proof.Ed448.Group.Projective
public import VerifiedGarbage.Proof.X448.BaseTable
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# edwards448: the tables of the signed comb of 2 combs of 5 teeth, 46 bits apart

`Impl/Ed448/HComb52.lean`'s literals checked by the kernel: comb `c`'s teeth
`Q_m = [2^(46 (5 c + m)) / 2] B` (`m < 5`) are a chain of doublings from `[1/2] B`
(`pointMul`), and entry `i` is `Q_4 + Σ_(m < 4) ±Q_m`, its signs the bits of `i`
(`checkRows`); the start is `[startVal] B`. So the comb encodes `[k] B` (`hcomb52Ok`) and
gives X448 of the base point (`hcomb52UOk`).
-/

@[expose] public section

namespace VG.Proof.Ed448.HComb52

set_option exponentiation.threshold 1024

open Spec.Ed448 (Point pointAdd)
open Spec.X448 (Fe)
open VG.Proof.Ed448 (Rep baseAff dZ double double_rep pointAdd_rep pointMul_rep basePoint_rep negPoint)
open VG.Proof.X448 (basePt basePt_rep)
open VG.Proof.Ed448.HComb
open Impl.Ed448.HComb52
open Finset
open EdwardsLaw

/-- The inverse of 2 modulo `L`. -/
def half : Nat := (Spec.Ed448.L + 1) / 2

/-- `n` doublings. -/
def dblN : Nat → Point → Point
  | 0, p => p
  | n + 1, p => dblN n (double p)

theorem dblN_rep {a : EPoint dZ} : ∀ n {p : Point}, Rep p a → Rep (dblN n p) ((2 ^ n : ℤ) • a)
  | 0, p, h => by simpa [dblN] using h
  | n + 1, p, h => by
    have := dblN_rep n (double_rep h)
    rw [← two_zsmul, smul_smul] at this
    rw [dblN, pow_succ]
    exact this

/-- `q` or its negation, for the bit `b`. -/
def sgnPt (b : Nat) (q : Point) : Point := if b = 1 then q else negPoint q

/-- Entry `i`: `Q_4 + Σ_(m < 4) ±Q_m`. -/
def sumE (q0 q1 q2 q3 q4 : Point) (i : Nat) : Point :=
  pointAdd (pointAdd (pointAdd (pointAdd q4 (sgnPt (i % 2) q0)) (sgnPt (i / 2 % 2) q1))
    (sgnPt (i / 4 % 2) q2)) (sgnPt (i / 8 % 2) q3)

/-- The affine `e` represents what `p` does. -/
def same (e : Fe × Fe) (p : Point) : Bool := e.1 * p.Z == p.X && e.2 * p.Z == p.Y && p.Z != 0

/-- A comb's 16 entries, from its teeth. -/
def checkComb (q0 q1 q2 q3 q4 : Point) (row : List (Fe × Fe)) : Bool :=
  row.length == 16 && (List.range 16).all fun i => same (row.getD i (0, 1)) (sumE q0 q1 q2 q3 q4 i)

/-- Each comb's entries, from its first tooth `q0`. -/
def checkRows (q0 : Point) : List (List (Fe × Fe)) → Bool
  | [] => true
  | row :: rest =>
    checkComb q0 (dblN 46 q0) (dblN 46 (dblN 46 q0)) (dblN 46 (dblN 46 (dblN 46 q0)))
      (dblN 46 (dblN 46 (dblN 46 (dblN 46 q0)))) row &&
    checkRows (dblN 46 (dblN 46 (dblN 46 (dblN 46 (dblN 46 q0))))) rest

private theorem rows_check : checkRows (Spec.Ed448.pointMul half Spec.Ed448.basePoint) rows = true := by
  decide +kernel

private theorem rows_length : rows.length = 2 := by decide

theorem same_rep {e : Fe × Fe} {p : Point} {a : EPoint dZ} (h : Rep p a) (hc : same e p = true) :
    Rep (basePt e) a := by
  simp only [same, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  exact basePt_rep h hc.1.1 hc.1.2

theorem sgnPt_rep {b : Nat} (hb : b < 2) {q : Point} {v : ℤ} (h : Rep q (v • baseAff)) :
    Rep (sgnPt b q) ((sg b * v) • baseAff) := by
  rcases (show b = 0 ∨ b = 1 by omega_arith) with rfl | rfl
  · simp only [sgnPt, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, show sg 0 = -1 from rfl, neg_one_mul, neg_zsmul]
    exact h.neg
  · simp only [sgnPt, ↓reduceIte, show sg 1 = 1 from rfl, one_mul]
    exact h

theorem checkComb_ok {q0 q1 q2 q3 q4 : Point} {v : ℤ} (h0 : Rep q0 (v • baseAff))
    (h1 : Rep q1 ((2 ^ 46 * v) • baseAff)) (h2 : Rep q2 ((2 ^ 92 * v) • baseAff))
    (h3 : Rep q3 ((2 ^ 138 * v) • baseAff)) (h4 : Rep q4 ((2 ^ 184 * v) • baseAff))
    {row : List (Fe × Fe)} (hc : checkComb q0 q1 q2 q3 q4 row = true) {i : Nat} (hi : i < 16) :
    Rep (basePt (row.getD i (0, 1)))
      (((2 ^ 184 + ∑ m ∈ range 4, sg (i / 2 ^ m % 2) * 2 ^ (m * 46)) * v) • baseAff) := by
  simp only [checkComb, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  refine same_rep ?_ (hc.2 i hi)
  have e := pointAdd_rep (pointAdd_rep (pointAdd_rep (pointAdd_rep h4 (sgnPt_rep (Nat.mod_lt i (by decide)) h0))
    (sgnPt_rep (Nat.mod_lt (i / 2) (by decide)) h1)) (sgnPt_rep (Nat.mod_lt (i / 4) (by decide)) h2))
    (sgnPt_rep (Nat.mod_lt (i / 8) (by decide)) h3)
  simp only [← add_zsmul] at e
  convert e using 2
  · rfl
  · simp only [sum_range_succ, sum_range_zero, pow_zero, Nat.div_one, pow_one, zero_add]
    norm_num
    ring

theorem checkRows_ok : ∀ (rs : List (List (Fe × Fe))) {q0 : Point} {v : ℤ}, Rep q0 (v • baseAff) →
    checkRows q0 rs = true → ∀ c < rs.length, ∀ i < 16,
      Rep (basePt ((rs.getD c []).getD i (0, 1)))
        (((2 ^ 184 + ∑ m ∈ range 4, sg (i / 2 ^ m % 2) * 2 ^ (m * 46)) * (2 ^ (230 * c) * v)) • baseAff)
  | [], _, _, _, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | row :: rest, q0, v, h, hc, c, hcl => by
    simp only [checkRows, Bool.and_eq_true] at hc
    have d : ∀ {p : Point} {w : ℤ}, Rep p (w • baseAff) → Rep (dblN 46 p) ((2 ^ 46 * w) • baseAff) :=
      fun hp => by have := dblN_rep 46 hp; rwa [smul_smul] at this
    have h1 := d h
    have h2 := d h1
    have h3 := d h2
    have h4 := d h3
    have h5 := d h4
    rw [← mul_assoc] at h2 h3 h4 h5; rw [← mul_assoc] at h3 h4 h5; rw [← mul_assoc] at h4 h5
    rw [← mul_assoc] at h5
    norm_num at h2 h3 h4 h5
    cases c with
    | zero =>
      intro i hi
      have := checkComb_ok h h1 h2 h3 h4 hc.1 hi
      simpa using this
    | succ c =>
      intro i hi
      have := checkRows_ok rest h5 hc.2 c (by simp only [List.length_cons] at hcl; omega_arith) i hi
      rw [List.getD_cons_succ]
      convert this using 3
      rw [show 230 * (c + 1) = 230 * c + 230 by ring, pow_add]
      ring

/-- `[half] B`. -/
theorem half_rep : Rep (Spec.Ed448.pointMul half Spec.Ed448.basePoint) ((half : ℤ) • baseAff) := by
  have := pointMul_rep half basePoint_rep
  rwa [← natCast_zsmul] at this

/-- **The table**: entry `i` of comb `c` represents `[w c i · half] B`. -/
theorem table_rep : TableRep table 5 2 46 half := fun c hc i hi => by
  have h := checkRows_ok rows half_rep rows_check c (by rw [rows_length]; exact hc) i hi
  rw [wv]
  convert h using 2
  · rfl
  · rw [show c * 5 * 46 = 230 * c by ring]
    simp only [Nat.reduceSub]
    ring

private def startCheck (p : Point) : Bool := same start p

private theorem start_check : startCheck (Spec.Ed448.pointMul startVal Spec.Ed448.basePoint) = true := by
  decide +kernel

theorem start_rep : Rep (basePt start) ((startVal : ℤ) • baseAff) := by
  have := pointMul_rep startVal basePoint_rep
  rw [← natCast_zsmul] at this
  exact same_rep this start_check

private theorem start_cong :
    (2 ^ (46 - 1) * (startVal : ℤ)) % Spec.Ed448.L = ((half : ℤ) * (2 ^ (2 * 5 * 46) - 1)) % Spec.Ed448.L := by
  decide +kernel

private theorem half_cong : (2 * (half : ℤ)) % Spec.Ed448.L = 1 := by decide +kernel

/-- **The comb of 2 combs of 5 teeth** encodes `[k] B`. -/
theorem hcomb52Ok : HCombOk table 5 2 46 start :=
  hcombOk_of table_rep (by decide) (by decide) start_rep start_cong half_cong (by decide)

/-- **The comb of 2 combs of 5 teeth** gives X448 of the base point. -/
theorem hcomb52UOk : HCombUOk table 5 2 46 start :=
  hcombUOk_of table_rep (by decide) (by decide) start_rep start_cong half_cong (by decide)

end VG.Proof.Ed448.HComb52
