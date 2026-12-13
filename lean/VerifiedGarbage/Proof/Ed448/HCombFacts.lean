module

public import VerifiedGarbage.Proof.Ed448.HComb
public import VerifiedGarbage.Proof.Ed448.Group.Projective
public import VerifiedGarbage.Proof.X448.BaseTable
import VerifiedGarbage.Proof.X448.BaseAdd
import VerifiedGarbage.Proof.X448.BaseDigits
import VerifiedGarbage.Proof.X448.Bytes
import VerifiedGarbage.Proof.X448.Invert
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

-- separate module: the comb's algebra (Mathlib's sums and `ring`), kept out of the light `HComb` and of
-- each table's check

/-!
# edwards448: the signed comb over `[1/2] B` agrees with the specification

Untrusted and target-independent, and heavy, as `SignedCombFacts.lean`: the group
law over `ZMod p`, and `B`'s order `L` (`L_smul`, the kernel's evaluation of
`[L] B`), so that a multiple of `B` depends only on its class modulo `L`
(`smul_congr`).

For a table whose entry `i` of comb `c` represents `[w c i · u] B`, `u` the
inverse of 2 modulo `L` and `w` the comb's weight of the index (`wv`), comb
`c`'s signed entry at column `j` represents `[u Σ_(i < t) (2 b_p - 1) 2^(p - j)] B`
over its teeth `p` (`entry_rep`, by `sign_wv`); a column adds them over the
combs (`column_rep`), and the run doubles between columns (`run_rep`), so that
the comb represents `[2^(s-1) c₀ + u Σ_(p < N) (2 b_p - 1) 2^p] B` (`flat_eq`,
`allSum_eq`), which is `[k] B` for a start `[c₀] B` with
`2^(s-1) c₀ ≡ u (2^N - 1)` (`hcomb_rep`).
-/

@[expose] public section

namespace VG.Proof.Ed448.HComb

set_option exponentiation.threshold 1024

open Spec.Ed448 (Point)
open Spec.X448 (Fe)
open EdwardsLaw
open VG.Proof.Ed448 (Rep baseAff dZ double double_rep identity_rep pointMul_rep
  basePoint_rep encodePoint_rep negPoint)
open VG.Proof.X448 (negAff addPt addPt_rep basePt basePt_neg)
open Finset

/-- The affine addition is `addPt` with `Z = 1`. -/
theorem affAdd_basePt (p : Point) (q : Fe × Fe) :
    VG.Proof.Ed448.affAdd p q = addPt p (basePt q) := by
  simp only [VG.Proof.Ed448.affAdd, addPt, basePt, Point.mk.injEq]
  refine ⟨Ed448.toZ_inj.1 ?_, Ed448.toZ_inj.1 ?_, Ed448.toZ_inj.1 ?_⟩ <;>
    simp only [toZ_add, toZ_sub, toZ_mul, toZ_zero, toZ_one] <;> ring

/-! ## The order of `B` -/

private def orderCheck (p : Point) : Bool := p.X == 0 && p.Y == p.Z && p.Z != 0

private theorem order_check : orderCheck (Spec.Ed448.pointMul Spec.Ed448.L Spec.Ed448.basePoint) = true := by
  decide +kernel

/-- `[L] B` is the neutral point. -/
theorem L_smul : (Spec.Ed448.L : ℤ) • baseAff = 0 := by
  have hp := pointMul_rep Spec.Ed448.L basePoint_rep
  have hc := order_check
  simp only [orderCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hx, hy⟩, hz⟩ := hc
  have h0 : Rep (Spec.Ed448.pointMul Spec.Ed448.L Spec.Ed448.basePoint) 0 := by
    refine identity_rep.of_proj (Ed448.toZ_ne_zero.2 hz) ?_ ?_
    · show Ed448.toZ _ * Ed448.toZ 1 = Ed448.toZ 0 * Ed448.toZ _
      rw [hx, Ed448.toZ_zero, zero_mul, zero_mul]
    · show Ed448.toZ _ * Ed448.toZ 1 = Ed448.toZ 1 * Ed448.toZ _
      rw [hy, mul_comm]
  rw [natCast_zsmul]
  exact hp.toAffine_eq.symm.trans h0.toAffine_eq

/-- Multiples of `B` congruent modulo `L` are equal. -/
theorem smul_congr {a b : ℤ} (h : a % Spec.Ed448.L = b % Spec.Ed448.L) : a • baseAff = b • baseAff := by
  obtain ⟨m, hm⟩ : (Spec.Ed448.L : ℤ) ∣ a - b := Int.ModEq.dvd h.symm
  have e : a = b + m * Spec.Ed448.L := by linear_combination hm
  rw [e, add_zsmul, mul_zsmul, L_smul, zsmul_zero, add_zero]

/-! ## The digits' sum -/

/-- `±1` for the bit `b`: `2 b - 1`. -/
def sg (b : Nat) : ℤ := 2 * (b : ℤ) - 1

/-- Comb `c`'s teeth `i < m` at column `j`, each `±2^((c t + i) s)`. -/
def toothSum (t s k c j m : Nat) : ℤ :=
  ∑ i ∈ range m, sg (bit k ((c * t + i) * s + j)) * 2 ^ ((c * t + i) * s)

/-- Column `j`'s combs `c < m`. -/
def colSum (t s k j m : Nat) : ℤ := ∑ c ∈ range m, toothSum t s k c j t

/-- `Σ_(p < P) (2 b_p - 1) 2^p`. -/
def flat (k P : Nat) : ℤ := ∑ p ∈ range P, sg (bit k p) * 2 ^ p

theorem flat_eq (k : Nat) : ∀ P, flat k P = 2 * ((k % 2 ^ P : Nat) : ℤ) - 2 ^ P + 1
  | 0 => by simp [flat]
  | P + 1 => by
    rw [flat, sum_range_succ, ← flat, flat_eq k P, Nat.mod_pow_succ]
    simp only [sg, bit]; push_cast; ring

/-- The teeth `q < Q` of every comb, `s` bits apart, at columns `j < s`, are the bits below
`Q s`. -/
theorem flat_split (k s : Nat) : ∀ Q, flat k (Q * s) =
    ∑ q ∈ range Q, ∑ j ∈ range s, sg (bit k (q * s + j)) * 2 ^ (q * s + j)
  | 0 => by simp [flat]
  | Q + 1 => by
    rw [sum_range_succ, ← flat_split k s Q, flat, flat, Nat.succ_mul, sum_range_add]

/-- The columns' weighted sums are the bits' (`p = (c t + i) s + j`). -/
theorem allSum_eq (t n s k : Nat) :
    ∑ j ∈ range s, 2 ^ j * colSum t s k j n = flat k (n * t * s) := by
  rw [flat_split k s (n * t), sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [colSum, mul_sum]
  have e : ∀ m, ∑ q ∈ range (m * t), sg (bit k (q * s + j)) * 2 ^ (q * s + j) =
      ∑ c ∈ range m, 2 ^ j * toothSum t s k c j t := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, toothSum, mul_sum]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      rw [pow_add]; ring
  exact (e n).symm

/-! ## The entries -/

/-- The weight of index `i` in comb `c`: `2^(c t s) (2^((t-1) s) + Σ_(m < t-1) (2 i_m - 1) 2^(m s))`. -/
def wv (t s c i : Nat) : ℤ :=
  2 ^ (c * t * s) * (2 ^ ((t - 1) * s) + ∑ m ∈ range (t - 1), sg (i / 2 ^ m % 2) * 2 ^ (m * s))

/-- Bit `m` of the index: 1 exactly if tooth `m`'s bit is the top's. -/
theorem idxGo_bit (t s k c j tp : Nat) (ht : tp < 2) : ∀ M m, m < M →
    idxGo t s k c j tp M / 2 ^ m % 2 = 1 - (bit k ((c * t + m) * s + j) ^^^ tp)
  | 0, m, h => absurd h (Nat.not_lt_zero _)
  | M + 1, m, h => by
    have hx := xnor_lt _ _ (bit_lt k ((c * t + M) * s + j)) ht
    have hl := idxGo_lt t s k c j tp ht M
    rw [idxGo]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [← idxGo_bit t s k c j tp ht M m h]
      obtain ⟨d, hd⟩ : ∃ d, M = m + 1 + d := ⟨M - m - 1, by omega_arith⟩
      have e : (1 - (bit k ((c * t + M) * s + j) ^^^ tp)) * 2 ^ M =
          ((1 - (bit k ((c * t + M) * s + j) ^^^ tp)) * 2 ^ d * 2) * 2 ^ m := by
        rw [hd, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
      rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.add_mul_mod_self_right]
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hl, Nat.zero_add,
        Nat.mod_eq_of_lt hx]

/-- The signed weight of comb `c`'s index at column `j` is the sum of its teeth. -/
theorem sign_wv (t s k c j : Nat) (ht : 1 ≤ t) :
    sg (top t s k c j) * wv t s c (idx t s k c j) = toothSum t s k c j t := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega_arith⟩
  have htp : top (t' + 1) s k c j < 2 := bit_lt _ _
  have hb : ∀ m ∈ range t', sg (top (t' + 1) s k c j) * sg (idx (t' + 1) s k c j / 2 ^ m % 2) =
      sg (bit k ((c * (t' + 1) + m) * s + j)) := fun m hm => by
    rw [idx, Nat.add_sub_cancel, idxGo_bit _ _ _ _ _ _ htp _ _ (mem_range.1 hm)]
    have := bit_lt k ((c * (t' + 1) + m) * s + j)
    generalize bit k ((c * (t' + 1) + m) * s + j) = b at this ⊢
    generalize top (t' + 1) s k c j = tp at htp ⊢
    rcases (show b = 0 ∨ b = 1 by omega_arith) with rfl | rfl <;>
      rcases (show tp = 0 ∨ tp = 1 by omega_arith) with rfl | rfl <;> decide
  have e1 : ∀ m ∈ range t', sg (top (t' + 1) s k c j) *
      (2 ^ (c * (t' + 1) * s) * (sg (idx (t' + 1) s k c j / 2 ^ m % 2) * 2 ^ (m * s))) =
      sg (bit k ((c * (t' + 1) + m) * s + j)) * 2 ^ ((c * (t' + 1) + m) * s) := fun m hm => by
    rw [← hb m hm, add_mul, pow_add]; ring
  rw [wv, toothSum, sum_range_succ, Nat.add_sub_cancel,
    show ∀ (a b x y : ℤ), a * (b * (x + y)) = a * b * x + a * (b * y) from fun a b x y => by ring,
    mul_sum, mul_sum, sum_congr rfl e1, add_comm]
  congr 1
  simp only [top, Nat.add_sub_cancel]
  rw [add_mul, pow_add]; ring

variable {tbl : Nat → Nat → Fe × Fe} {t n s : Nat} {u : ℤ}

/-- What the comb needs of its table: entry `i` of comb `c` represents `[w c i · u] B`. -/
def TableRep (tbl : Nat → Nat → Fe × Fe) (t n s : Nat) (u : ℤ) : Prop :=
  ∀ c < n, ∀ i < 2 ^ (t - 1), Rep (basePt (tbl c i)) ((wv t s c i * u) • baseAff)

/-- Comb `c`'s signed entry at column `j`. -/
theorem entry_rep (htb : TableRep tbl t n s u) (ht : 1 ≤ t) (k j : Nat) {c : Nat} (hc : c < n) :
    Rep (basePt (entry tbl t s k c j)) ((u * toothSum t s k c j t) • baseAff) := by
  have hr := htb c hc _ (idx_lt t s k c j)
  have hs := sign_wv t s k c j ht
  rw [entry]
  have htp := bit_lt k ((c * t + (t - 1)) * s + j)
  split
  · next h =>
    rw [h, show sg 1 = 1 from rfl, one_mul] at hs
    rw [← hs, mul_comm]; exact hr
  · next h =>
    have h0 : top t s k c j = 0 := by simp only [top] at h ⊢; omega_arith
    rw [h0, show sg 0 = -1 from rfl, neg_one_mul] at hs
    rw [basePt_neg, ← hs, mul_neg, neg_zsmul, mul_comm]
    exact hr.neg

/-- A column adds the combs' signed entries. -/
theorem column_rep (htb : TableRep tbl t n s u) (ht : 1 ≤ t) (k j : Nat) :
    ∀ c ≤ n, ∀ {p : Point} {a : ℤ}, Rep p (a • baseAff) →
      Rep (column tbl t s k j p c) ((a + u * colSum t s k j c) • baseAff)
  | 0, _, p, a, h => by simpa [column, colSum] using h
  | c + 1, hc, p, a, h => by
    have he := entry_rep htb ht k j (c := c) (by omega_arith)
    have hp := addPt_rep h he
    rw [← add_zsmul] at hp
    have := column_rep htb ht k j c (by omega_arith) hp
    rw [column, colSum, sum_range_succ, ← colSum]
    convert this using 2; ring

/-- The run doubles between columns. -/
theorem run_rep (htb : TableRep tbl t n s u) (ht : 1 ≤ t) (k : Nat) :
    ∀ j, ∀ {p : Point} {a : ℤ}, Rep p (a • baseAff) →
      Rep (run tbl t n s k p (j + 1))
        ((2 ^ j * a + u * ∑ j' ∈ range (j + 1), 2 ^ j' * colSum t s k j' n) • baseAff)
  | 0, p, a, h => by
    have := column_rep htb ht k 0 n le_rfl h
    simp only [run, zero_add, sum_range_one, pow_zero, one_mul]
    exact this
  | j + 1, p, a, h => by
    have hc := column_rep htb ht k (j + 1) n le_rfl h
    have hd := double_rep hc
    rw [← add_zsmul] at hd
    have := run_rep htb ht k j hd
    rw [run]
    convert this using 2
    rw [sum_range_succ _ (j + 1), pow_succ]
    ring

/-- **The comb represents `[k] B`**, for a start `[c₀] B` with `2^(s-1) c₀ ≡ u (2^N - 1)` and
`2 u ≡ 1` modulo `L`, and `k < 2^N`, `N = n t s`. -/
theorem hcomb_rep (htb : TableRep tbl t n s u) (ht : 1 ≤ t) (hs : 1 ≤ s) {C : Fe × Fe} {c₀ : ℤ}
    (hC : Rep (basePt C) (c₀ • baseAff))
    (hc₀ : (2 ^ (s - 1) * c₀) % Spec.Ed448.L = (u * (2 ^ (n * t * s) - 1)) % Spec.Ed448.L)
    (hu : (2 * u) % Spec.Ed448.L = 1) {k : Nat} (hk : k < 2 ^ (n * t * s)) :
    Rep (hcomb tbl t n s C k) ((k : ℤ) • baseAff) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega_arith⟩
  have h := run_rep htb ht k s' hC
  rw [allSum_eq, flat_eq, Nat.mod_eq_of_lt hk] at h
  unfold hcomb
  rw [smul_congr (b := (k : ℤ)) ?_] at h
  · exact h
  rw [Nat.add_sub_cancel] at hc₀
  have d1 : (Spec.Ed448.L : ℤ) ∣ 2 ^ s' * c₀ - u * (2 ^ (n * t * (s' + 1)) - 1) :=
    Int.ModEq.dvd (n := Spec.Ed448.L) hc₀.symm
  have d2 : (Spec.Ed448.L : ℤ) ∣ 2 * u - 1 := by
    have h1 : (2 * u) % Spec.Ed448.L = 1 % Spec.Ed448.L := by rw [hu]; decide
    exact (Int.ModEq.dvd h1.symm)
  have key : 2 ^ s' * c₀ + u * (2 * (k : ℤ) - 2 ^ (n * t * (s' + 1)) + 1) - k =
      (2 ^ s' * c₀ - u * (2 ^ (n * t * (s' + 1)) - 1)) + (2 * u - 1) * k := by ring
  exact (Int.modEq_iff_dvd.2 (by rw [key]; exact dvd_add d1 (dvd_mul_of_dvd_left d2 _))).symm

/-- The comb encodes `[k] B` for every scalar of 456 bits. -/
theorem hcombOk_of (htb : TableRep tbl t n s u) (ht : 1 ≤ t) (hs : 1 ≤ s) {C : Fe × Fe} {c₀ : ℤ}
    (hC : Rep (basePt C) (c₀ • baseAff))
    (hc₀ : (2 ^ (s - 1) * c₀) % Spec.Ed448.L = (u * (2 ^ (n * t * s) - 1)) % Spec.Ed448.L)
    (hu : (2 * u) % Spec.Ed448.L = 1) (hN : 456 ≤ n * t * s) : HCombOk tbl t n s C := fun k hk => by
  have h := hcomb_rep htb ht hs hC hc₀ hu (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hN))
  rw [encodePoint_rep h, encodePoint_rep (pointMul_rep k basePoint_rep), natCast_zsmul]

/-- X448 of the base point is the comb's u-coordinate. -/
theorem hcombUOk_of (htb : TableRep tbl t n s u) (ht : 1 ≤ t) (hs : 1 ≤ s) {C : Fe × Fe} {c₀ : ℤ}
    (hC : Rep (basePt C) (c₀ • baseAff))
    (hc₀ : (2 ^ (s - 1) * c₀) % Spec.Ed448.L = (u * (2 ^ (n * t * s) - 1)) % Spec.Ed448.L)
    (hu : (2 * u) % Spec.Ed448.L = 1) (hN : 448 ≤ n * t * s) : HCombUOk tbl t n s C := fun kb => by
  have hlt : Spec.X448.decodeScalar448 kb < 2 ^ 448 := by
    rw [Spec.X448.decodeScalar448, VG.Proof.X448.decodeLittleEndian_eq]
    refine Nat.lt_of_lt_of_le (VG.Proof.X25519.leNum_lt _) ?_
    rw [show (2 : Nat) ^ 448 = 256 ^ 56 by decide +kernel]
    exact Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hb))]
    rfl
  · have h := hcomb_rep htb ht hs hC hc₀ hu (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hN))
    rw [natCast_zsmul] at h
    refine VG.Proof.X448.Edwards.x448_basePoint kb _ ?_
    rw [VG.Proof.X448.invert_eq]
    exact VG.Proof.X448.u_rep h

end VG.Proof.Ed448.HComb
