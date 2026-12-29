module

public import VerifiedGarbage.Impl.Ed25519.HCombTable
public import VerifiedGarbage.Proof.Ed25519.WindowConstants
public import VerifiedGarbage.Proof.Ed25519.CombDigits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the tables' check and the comb's sum, which no target's code enters

/-!
# Ed25519's signed comb of 13 combs of 5 teeth: its tables and its digits

Hamburg's signed comb over `[1/2] B`: the scalar's bits `b_p` (`p < 260`) are read as the signs
`2 b_p - 1`, whose sum `Σ_p (2 b_p - 1) 2^p` is `2 S - (2^260 - 1)` (`flat_eq`), so no scalar needs
recoding. Round `j < 4` reads, for each comb `c < 13`, the chunk of the bits `20 c + 4 i + j`,
`i < 5` (`chunk`); its top bit is the sign of the entry, and the others, each compared with it, the
entry's index.

The kernel checks the tables against the specification's addition (`checkRows`), from the teeth
`[2^(20 c + 4 i) / 2] B`, a chain of its doublings. `combEntry_ok` is a chunk's signed entry, and
`accVal_sum` the sum that 4 rounds leave, each of a doubling and thirteen entries: `[S] B`.
-/

@[expose] public section

namespace VG.Proof.Ed25519.HComb

open VG.Spec.Ed25519 VG.Impl.Ed25519.HComb VG.Proof.Ed25519 Edwards
open Spec.X25519 (Fe)
open Finset

set_option exponentiation.threshold 1024

/-! ## The tables -/

/-- The inverse of 2 modulo the group's order. -/
def half : Nat := (L + 1) / 2

/-- `±1` for the bit `b`: `2 b - 1`. -/
def sg (b : Nat) : ℤ := 2 * (b : ℤ) - 1

/-- `q` or its negation, for the bit `b`. -/
def sgnPt (b : Nat) (q : Point) : Point := if b = 1 then q else negPoint q

theorem sgnPt_rep {b : Nat} (hb : b < 2) {q : Point} {v : ℤ} (h : Rep q (v • baseAff)) :
    Rep (sgnPt b q) ((sg b * v) • baseAff) := by
  rcases (show b = 0 ∨ b = 1 by omega_arith) with rfl | rfl
  · rw [show sg 0 = -1 from rfl, neg_one_mul, neg_smul]; exact h.neg
  · rw [show sg 1 = 1 from rfl, one_mul]; exact h

/-- Entry `i`: `q4 + Σ_(m < 4) ±q_m`, the signs the bits of `i`. -/
def sumE (q0 q1 q2 q3 q4 : Point) (i : Nat) : Point :=
  pointAdd (pointAdd (pointAdd (pointAdd q4 (sgnPt (i % 2) q0)) (sgnPt (i / 2 % 2) q1))
    (sgnPt (i / 4 % 2) q2)) (sgnPt (i / 8 % 2) q3)

/-- The affine `q` is `p`. -/
def same (q : Fe × Fe) (p : Point) : Bool := q.1 * p.Z == p.X && q.2 * p.Z == p.Y && p.Z != 0

theorem same_rep {p : Point} {a : EPoint dZ} (h : Rep p a) {q : Fe × Fe} (hc : same q p = true) :
    Rep (combPt q) a := by
  simp only [same, Bool.and_eq_true, beq_iff_eq] at hc
  exact combPt_rep h hc.1.1 hc.1.2

/-- A comb's sixteen entries, from its teeth. -/
def checkComb (q0 q1 q2 q3 q4 : Point) (row : List (Fe × Fe × Fe)) : Bool :=
  (List.range 16).all fun i => same (uncache (row.getD i (1, 1, 0))) (sumE q0 q1 q2 q3 q4 i)

/-- The combs' entries, from the first tooth of the first comb. -/
def checkRows (q0 : Point) : List (List (Fe × Fe × Fe)) → Bool
  | [] => true
  | row :: rest =>
    let q1 := pointMul 16 q0
    let q2 := pointMul 16 q1
    let q3 := pointMul 16 q2
    let q4 := pointMul 16 q3
    checkComb q0 q1 q2 q3 q4 row && checkRows (pointMul 16 q4) rest

/-- The weight of index `i`: `2^16 + Σ_(m < 4) (2 i_m - 1) 2^(4 m)`. -/
def wt (i : Nat) : ℤ := 2 ^ 16 + sg (i % 2) + sg (i / 2 % 2) * 2 ^ 4 + sg (i / 4 % 2) * 2 ^ 8 + sg (i / 8 % 2) * 2 ^ 12

theorem checkComb_ok {q0 q1 q2 q3 q4 : Point} {v : ℤ} (h0 : Rep q0 (v • baseAff))
    (h1 : Rep q1 ((2 ^ 4 * v) • baseAff)) (h2 : Rep q2 ((2 ^ 8 * v) • baseAff))
    (h3 : Rep q3 ((2 ^ 12 * v) • baseAff)) (h4 : Rep q4 ((2 ^ 16 * v) • baseAff))
    {row : List (Fe × Fe × Fe)} (hc : checkComb q0 q1 q2 q3 q4 row = true) {i : Nat} (hi : i < 16) :
    Rep (combPt (uncache (row.getD i (1, 1, 0)))) ((wt i * v) • baseAff) := by
  simp only [checkComb, List.all_eq_true, List.mem_range] at hc
  refine same_rep ?_ (hc i hi)
  have e := pointAdd_rep (pointAdd_rep (pointAdd_rep (pointAdd_rep h4 (sgnPt_rep (Nat.mod_lt i (by decide)) h0))
    (sgnPt_rep (Nat.mod_lt (i / 2) (by decide)) h1)) (sgnPt_rep (Nat.mod_lt (i / 4) (by decide)) h2))
    (sgnPt_rep (Nat.mod_lt (i / 8) (by decide)) h3)
  simp only [← add_smul] at e
  have hw : wt i * v = 2 ^ 16 * v + sg (i % 2) * v + sg (i / 2 % 2) * (2 ^ 4 * v) +
      sg (i / 4 % 2) * (2 ^ 8 * v) + sg (i / 8 % 2) * (2 ^ 12 * v) := by simp only [wt]; ring
  rw [hw]; exact e

theorem checkRows_ok : ∀ (rs : List (List (Fe × Fe × Fe))) {q0 : Point} {v : ℤ}, Rep q0 (v • baseAff) →
    checkRows q0 rs = true → ∀ c < rs.length, ∀ i < 16,
      Rep (combPt (uncache ((rs.getD c []).getD i (1, 1, 0)))) ((wt i * (2 ^ (20 * c) * v)) • baseAff)
  | [], _, _, _, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | row :: rest, q0, v, h, hc, c, hcl => by
    simp only [checkRows, Bool.and_eq_true] at hc
    have d : ∀ {p : Point} {w : ℤ}, Rep p (w • baseAff) → Rep (pointMul 16 p) ((2 ^ 4 * w) • baseAff) :=
      fun {p w} hp => by
        have := pointMul_rep 16 hp
        rwa [← natCast_zsmul, smul_smul, show ((16 : Nat) : ℤ) = 2 ^ 4 by norm_num] at this
    have h1 := d h
    have h2 := d h1
    have h3 := d h2
    have h4 := d h3
    have h5 := d h4
    simp only [← mul_assoc, ← pow_add, Nat.reduceAdd] at h2 h3 h4 h5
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
      rw [show 20 * (c + 1) = 20 * c + 20 by ring, pow_add]
      ring

private theorem table_length :
    combTable.length = 13 ∧ combTable.all (fun row => row.length == 16) = true := by decide +kernel

private theorem table_check : checkRows (pointMul half basePoint) combTable = true := by decide +kernel

private theorem table_cached :
    combTable.all (fun row => row.all fun e => decide (recache e = e)) = true := by decide +kernel

theorem half_rep : Rep (pointMul half basePoint) ((half : ℤ) • baseAff) := by
  rw [natCast_zsmul]; exact pointMul_rep half basePoint_rep

/-- Entry `i` of comb `c` represents `[wt i 2^(20 c) / 2] B`, with `Z = 1`. -/
theorem combCached_ok {c i : Nat} (hc : c < 13) (hi : i < 16) :
    ∃ q, combCached c (i + 1) = cache q ∧ q.Z = 1 ∧ Rep q ((wt i * (2 ^ (20 * c) * half)) • baseAff) := by
  have hrow : (combTable.getD c []) ∈ combTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [table_length.1]; exact hc)]
    exact List.getElem_mem _
  have hlen : (combTable.getD c []).length = 16 :=
    beq_iff_eq.mp (List.all_eq_true.mp table_length.2 _ hrow)
  have hmem : (combTable.getD c []).getD i (1, 1, 0) ∈ combTable.getD c [] := by
    have hk' : i < (combTable.getD c []).length := by rw [hlen]; exact hi
    rw [List.getD_eq_getElem?_getD (l := combTable.getD c []), List.getElem?_eq_getElem hk']
    exact List.getElem_mem _
  have hre := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table_cached _ hrow) _ hmem)
  refine ⟨combPt (uncache ((combTable.getD c []).getD i (1, 1, 0))), ?_, rfl,
    checkRows_ok combTable half_rep table_check c (by rw [table_length.1]; exact hc) i hi⟩
  simp only [combCached, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  generalize (combTable.getD c []).getD i (1, 1, 0) = e at hre
  obtain ⟨a, b, c⟩ := e
  simp only [recache, Prod.mk.injEq] at hre
  simp only [cache, combPt, Point.mk.injEq]
  exact ⟨hre.1.symm, hre.2.1.symm, hre.2.2.symm, rfl⟩

/-! ## The start -/

/-- The multiple of `B` the comb starts at: `(2^260 - 1) / 2^5` modulo the group's order. -/
def combStartVal : Nat := 1130782121458165970933310400475467849911985888934131735150989331780033038773

private theorem start_check : same combStartAff (pointMul combStartVal basePoint) = true := by decide +kernel

theorem combStart_ok : Rep combStart ((combStartVal : ℤ) • baseAff) := by
  rw [natCast_zsmul]
  exact same_rep (pointMul_rep combStartVal basePoint_rep) start_check

private theorem order_check : same (0, 1) (pointMul L basePoint) = true := by decide +kernel

/-- `[L] B` is the neutral point. -/
theorem L_smul : (L : ℤ) • baseAff = 0 := by
  have h := same_rep (pointMul_rep L basePoint_rep) order_check
  rw [natCast_zsmul]
  have h0 : Rep (combPt (0, 1)) 0 := identity_rep
  ext
  · have := h.x.symm.trans h0.x; exact mul_right_cancel₀ h.z this
  · have := h.y.symm.trans h0.y; exact mul_right_cancel₀ h.z this

/-- Multiples of `B` congruent modulo `L` are equal. -/
theorem smul_congr {a b : ℤ} (h : (L : ℤ) ∣ a - b) : a • baseAff = b • baseAff := by
  obtain ⟨m, hm⟩ := h
  have e : a = b + m * L := by linear_combination hm
  rw [e, add_smul, mul_smul, L_smul, smul_zero, add_zero]

/-! ## The digits -/

/-- The magnitude the selection counts down, one more than the entry's index, for the chunk `n`: its
low four bits' if the top bit is set, and their complement's if not. -/
def mag (n : Nat) : Nat := if n < 16 then 16 - n else n - 15

/-- The signs of the chunk `n`'s bits at their teeth: `Σ_(i < 5) (2 n_i - 1) 2^(4 i)`. -/
def teeth (n : Nat) : ℤ := sg (n % 2) + sg (n / 2 % 2) * 2 ^ 4 + sg (n / 4 % 2) * 2 ^ 8 + sg (n / 8 % 2) * 2 ^ 12 +
  sg (n / 16 % 2) * 2 ^ 16

/-- The multiple of `B` that comb `c` adds for the chunk `n`. -/
def dig (c n : Nat) : ℤ := teeth n * (2 ^ (20 * c) * half)

private theorem teeth_wt : ∀ n < 32, teeth n = if n < 16 then -wt (mag n - 1) else wt (mag n - 1) := by
  decide +kernel

/-- Entry `mag n` of table `c`, negated for a chunk whose top bit is clear, represents
`[dig c n] B`, with `Z = 1`. -/
theorem combEntry_ok (c n : Nat) (hc : c < 13) (hn : n < 32) :
    ∃ q, (if n < 16 then negCached (combCached c (mag n)) else combCached c (mag n)) = cache q ∧
      q.Z = 1 ∧ Rep q (dig c n • baseAff) := by
  obtain ⟨i, hi, hm⟩ : ∃ i < 16, mag n = i + 1 := ⟨mag n - 1, by unfold mag; split <;> omega_arith,
    by unfold mag; split <;> omega_arith⟩
  obtain ⟨q₀, hq₀, hz, hr⟩ := combCached_ok hc hi
  have ht := teeth_wt n hn
  rw [hm, Nat.add_sub_cancel] at ht
  rw [hm, dig]
  by_cases hlt : n < 16
  · refine ⟨negPoint q₀, by simp only [hlt, ↓reduceIte]; rw [hq₀, negCached_cache], hz, ?_⟩
    rw [ht, ite_eq_left hlt, neg_mul, neg_smul]
    exact hr.neg
  · refine ⟨q₀, by simp only [hlt, ↓reduceIte]; exact hq₀, hz, ?_⟩
    rw [ht, ite_eq_right hlt]
    exact hr

/-- Bit `p` of `S`. -/
def bit (S p : Nat) : Nat := S / 2 ^ p % 2

theorem bit_lt (S p : Nat) : bit S p < 2 := Nat.mod_lt _ (by decide)

/-- The chunk of comb `c` in round `j`: the bits `p + 4 i`, `i < 5`, from `p = 20 c + j`. -/
def chunk (S p : Nat) : Nat :=
  bit S p + 2 * bit S (p + 4) + 4 * bit S (p + 8) + 8 * bit S (p + 12) + 16 * bit S (p + 16)

private theorem bits5 {a b c d e : Nat} (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) (he : e < 2) :
    a + 2 * b + 4 * c + 8 * d + 16 * e < 32 ∧ (a + 2 * b + 4 * c + 8 * d + 16 * e) % 2 = a ∧
    (a + 2 * b + 4 * c + 8 * d + 16 * e) / 2 % 2 = b ∧ (a + 2 * b + 4 * c + 8 * d + 16 * e) / 4 % 2 = c ∧
    (a + 2 * b + 4 * c + 8 * d + 16 * e) / 8 % 2 = d ∧ (a + 2 * b + 4 * c + 8 * d + 16 * e) / 16 % 2 = e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega_arith

private theorem chunk_bits (S p : Nat) : chunk S p < 32 ∧ chunk S p % 2 = bit S p ∧
    chunk S p / 2 % 2 = bit S (p + 4) ∧ chunk S p / 4 % 2 = bit S (p + 8) ∧
    chunk S p / 8 % 2 = bit S (p + 12) ∧ chunk S p / 16 % 2 = bit S (p + 16) :=
  bits5 (bit_lt S p) (bit_lt S (p + 4)) (bit_lt S (p + 8)) (bit_lt S (p + 12)) (bit_lt S (p + 16))

theorem chunk_lt (S p : Nat) : chunk S p < 32 := (chunk_bits S p).1

theorem chunk_bit (S p : Nat) : ∀ i < 5, chunk S p / 2 ^ i % 2 = S / 2 ^ (p + 4 * i) % 2 := by
  obtain ⟨_, h0, h1, h2, h3, h4⟩ := chunk_bits S p
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega_arith) with rfl | rfl | rfl | rfl | rfl
  · rw [pow_zero, Nat.div_one]; exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem teeth_chunk (S p : Nat) : teeth (chunk S p) = sg (bit S p) + sg (bit S (p + 4)) * 2 ^ 4 +
    sg (bit S (p + 8)) * 2 ^ 8 + sg (bit S (p + 12)) * 2 ^ 12 + sg (bit S (p + 16)) * 2 ^ 16 := by
  obtain ⟨_, h0, h1, h2, h3, h4⟩ := chunk_bits S p
  rw [teeth, h0, h1, h2, h3, h4]

/-- What the combs `c' < c` add in round `j`. -/
def colVal (S j : Nat) : Nat → ℤ
  | 0 => 0
  | c + 1 => colVal S j c + dig c (chunk S (20 * c + j))

/-- The accumulator's multiple of `B` after `r` rounds, each a doubling and a column, from column 3
down. -/
def accVal (S : Nat) : Nat → ℤ
  | 0 => combStartVal
  | r + 1 => 2 * accVal S r + colVal S (3 - r) 13

/-- `Σ_(p < P) (2 b_p - 1) 2^p`. -/
def flat (S P : Nat) : ℤ := ∑ p ∈ range P, sg (bit S p) * 2 ^ p

theorem flat_eq (S : Nat) : ∀ P, flat S P = 2 * ((S % 2 ^ P : Nat) : ℤ) - 2 ^ P + 1
  | 0 => by simp [flat]
  | P + 1 => by
    rw [flat, sum_range_succ, ← flat, flat_eq S P, Nat.mod_pow_succ]
    simp only [sg, bit]; push_cast; ring

private theorem flat_split (S s : Nat) : ∀ Q, flat S (Q * s) =
    ∑ q ∈ range Q, ∑ j ∈ range s, sg (bit S (q * s + j)) * 2 ^ (q * s + j)
  | 0 => by simp [flat]
  | Q + 1 => by
    rw [sum_range_succ, ← flat_split S s Q, flat, flat, Nat.succ_mul, sum_range_add]

private theorem colVal_eq (S j : Nat) :
    2 ^ j * colVal S j 13 = half * ∑ q ∈ range 65, sg (bit S (q * 4 + j)) * 2 ^ (q * 4 + j) := by
  simp only [colVal, dig, teeth_chunk, sum_range_succ, sum_range_zero, zero_add, Nat.reduceMul, Nat.zero_mul,
    Nat.mul_zero, Nat.mul_one, pow_add, pow_zero, one_mul, Nat.add_right_comm _ j, Nat.reduceAdd,
    Nat.add_comm j]
  ring

theorem accVal_eq (S : Nat) : accVal S 4 = 2 ^ 4 * combStartVal + half * flat S 260 := by
  have h : accVal S 4 = 2 ^ 4 * combStartVal + ∑ j ∈ range 4, 2 ^ j * colVal S j 13 := by
    simp only [accVal, sum_range_succ, sum_range_zero, Nat.reduceSub]
    ring
  rw [h, sum_congr rfl fun j _ => colVal_eq S j, ← Finset.mul_sum, sum_comm, ← flat_split S 4 65]

private theorem start_cong : ((2 ^ 4 * combStartVal : ℤ) - half * (2 ^ 260 - 1)) % L = 0 := by decide +kernel

private theorem half_cong : (2 * (half : ℤ) - 1) % L = 0 := by decide +kernel

/-- **The comb's sum**: 4 rounds leave `[S] B`. -/
theorem accVal_sum {S : Nat} (hS : S < 2 ^ 256) : accVal S 4 • baseAff = (S : ℤ) • baseAff := by
  refine smul_congr ?_
  rw [accVal_eq, flat_eq, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) (by decide)))]
  have key : 2 ^ 4 * (combStartVal : ℤ) + half * (2 * (S : ℤ) - 2 ^ 260 + 1) - S =
      (2 ^ 4 * combStartVal - half * (2 ^ 260 - 1)) + (2 * half - 1) * S := by ring
  rw [key]
  exact dvd_add (Int.dvd_of_emod_eq_zero start_cong) (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero half_cong) _)

end VG.Proof.Ed25519.HComb
