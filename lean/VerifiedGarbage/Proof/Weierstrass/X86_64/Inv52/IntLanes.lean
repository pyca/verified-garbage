module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.UpdMath
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun

/-!
# The P-384 IFMA inversion on x86-64: the lanes' update, as integers

Lane `k` of the update (`UIn`) as `LIn` (`UIn.lin`): when the limbs in and the modulus's limbs are
below `2^52`, the limbs out are those of `LIn.out` (`lane_words`), whose number is the update's
(`LIn.value`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Proof.Divstep52 (word_add word_sub word_toNat word_of_toNat word_shr sar_word word_and_low sar)
local notation "word" => VG.Proof.Divstep52.word

theorem pp_lt (h : Bool) (a b : BitVec 64) : 0 ≤ pp h a b ∧ pp h a b < 2 ^ 52 := by
  have ha := Nat.mod_lt a.toNat (show 0 < 2 ^ 52 by decide)
  have hb := Nat.mod_lt b.toNat (show 0 < 2 ^ 52 by decide)
  have := Nat.mul_lt_mul'' ha hb
  cases h <;> simp only [pp, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> try positivity
  · have := Nat.mod_lt (a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide); omega
  · have : a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) / 2 ^ 52 < 2 ^ 52 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt_of_lt_of_le this (by norm_num)
    omega

theorem pp_true_eq {a b : BitVec 64} (ha : a.toNat < 2 ^ 52) (hb : b.toNat < 2 ^ 52) :
    pp true a b = ((a.toNat * b.toNat / 2 ^ 52 : Nat) : Int) := by
  simp only [pp, ite_true, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem pp_false_eq {a b : BitVec 64} (ha : a.toNat < 2 ^ 52) (hb : b.toNat < 2 ^ 52) :
    pp false a b = ((a.toNat * b.toNat % 2 ^ 52 : Nat) : Int) := by
  simp only [pp, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

namespace UIn

variable (U : UIn)

/-- Lane `k` as integers. -/
def lin (k : Nat) : LIn :=
  ⟨fun j => (U.x j k).toNat, fun j => (U.y j k).toNat, fun j => (U.m j k).toNat, (U.d k).toNat, (U.a k).toNat,
    (U.t k).toNat, U.b1 k, U.b2 k, (U.unb k).toInt⟩

/-- The limbs of lane `k`, its partner's and the modulus's are below `2^52`. -/
def Limbs (k : Nat) : Prop := ∀ j, j < 8 → (U.x j k).toNat < 2 ^ 52 ∧ (U.y j k).toNat < 2 ^ 52 ∧ (U.m j k).toNat < 2 ^ 52

theorem d_lt (k : Nat) : (U.d k).toNat < 2 ^ 52 := by
  unfold d; rw [BitVec.toNat_and]; exact lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem a_lt (k : Nat) : (U.a k).toNat < 2 ^ 52 := by
  unfold a; rw [BitVec.toNat_and]; exact lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem t_lt (k : Nat) : (U.t k).toNat < 2 ^ 52 := by
  unfold t; rw [BitVec.toNat_and]
  refine lt_of_le_of_lt Nat.and_le_left ?_
  rw [mad52_toNat, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add]
  simp only [Bool.false_eq_true, ite_false]
  have := Nat.mod_lt ((U.low k &&& MASK52).toNat % 2 ^ 52 * ((U.minv k).toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  omega

theorem hiW_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 8) : U.hiW j k = word ((U.lin k).hi j) := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  unfold hiW
  rw [hiPart_word, pp_true_eq (U.d_lt k) hx, pp_true_eq (U.a_lt k) hy, pp_true_eq (U.t_lt k) hm]
  unfold LIn.hi lin LIn.bit
  congr 1
  cases U.b1 k <;> cases U.b2 k <;> simp

theorem hi_bounds {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 8) :
    -2 ^ 53 ≤ (U.lin k).hi j ∧ (U.lin k).hi j < 3 * 2 ^ 52 := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  have e1 := pp_true_eq (U.d_lt k) hx; have e2 := pp_true_eq (U.a_lt k) hy; have e3 := pp_true_eq (U.t_lt k) hm
  have p1 := pp_lt true (U.d k) (U.x j k); have p2 := pp_lt true (U.a k) (U.y j k)
  have p3 := pp_lt true (U.t k) (U.m j k)
  unfold LIn.hi lin LIn.bit
  simp only []
  rw [← e1, ← e2, ← e3]
  cases U.b1 k <;> cases U.b2 k <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem lo_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 8) :
    (U.lin k).lo j = pp false (U.d k) (U.x j k) + pp false (U.a k) (U.y j k) + pp false (U.t k) (U.m j k) := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  rw [pp_false_eq (U.d_lt k) hx, pp_false_eq (U.a_lt k) hy, pp_false_eq (U.t_lt k) hm]; rfl

theorem lo_bounds {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 8) :
    0 ≤ (U.lin k).lo j ∧ (U.lin k).lo j < 3 * 2 ^ 52 := by
  rw [U.lo_eq h hj]
  have p1 := pp_lt false (U.d k) (U.x j k); have p2 := pp_lt false (U.a k) (U.y j k)
  have p3 := pp_lt false (U.t k) (U.m j k)
  omega

theorem car0_eq {k : Nat} (h : U.Limbs k) : U.car0 k = word ((U.lin k).car 0) := by
  unfold car0 low
  rw [show (0 : BitVec 64) = word 0 from rfl, mad52_word, mad52_word, mad52_word, word_shr]
  simp only [LIn.car]
  rw [U.lo_eq h (by decide)]
  have p1 := pp_lt false (U.d k) (U.x 0 k); have p2 := pp_lt false (U.a k) (U.y 0 k)
  have p3 := pp_lt false (U.t k) (U.m 0 k)
  congr 1
  omega

theorem carW_eq {k : Nat} (h : U.Limbs k) : ∀ j, j ≤ 7 →
    U.carW j k = word ((U.lin k).car j) ∧ -4 ≤ (U.lin k).car j ∧ (U.lin k).car j ≤ 8
  | 0, _ => by
    refine ⟨U.car0_eq h, ?_⟩
    have := U.lo_bounds h (j := 0) (by decide)
    simp only [LIn.car]; omega
  | j + 1, hj => by
    obtain ⟨ih, c1, c2⟩ := carW_eq h j (by omega)
    have hh := U.hi_bounds h (j := j) (by omega)
    have hl := U.lo_bounds h (j := j + 1) (by omega)
    have es : U.sumOf j k (U.carW j k) = word ((U.lin k).sum j) := by
      unfold sumOf
      rw [U.hiW_eq h (by omega), ih, loPart_word, LIn.sum, U.lo_eq h (by omega)]
      congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · show (U.sumOf j k (U.carW j k)).sshiftRight 52 = _
      rw [es]
      change sar _ 52 = _
      rw [sar_word (by unfold LIn.sum; omega) (by unfold LIn.sum; omega)]
      rfl
    · simp only [LIn.car]; omega
    · simp only [LIn.car]; omega

theorem sumW_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 7) : U.sumW j k = word ((U.lin k).sum j) := by
  obtain ⟨ih, -, -⟩ := U.carW_eq h j (by omega)
  unfold sumW sumOf
  rw [U.hiW_eq h (by omega), ih, loPart_word, LIn.sum, U.lo_eq h (by omega)]
  congr 1; ring

/-- The limbs out are those of `LIn.out`. -/
theorem outW_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 8) : U.outW j k = word ((U.lin k).out j) := by
  unfold outW LIn.out
  by_cases h7 : j < 7
  · simp only [h7, ite_true]
    rw [U.sumW_eq h h7, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num)]
  · obtain rfl : j = 7 := by omega
    simp only [show ¬ (7 < 7) from by decide, ite_false]
    rw [U.hiW_eq h (by decide), (U.carW_eq h 7 (by decide)).1, ← VG.Proof.Divstep52.word_of_toInt (U.unb k),
      word_sub, word_add]
    rfl

/-- The sums' and carries' bounds. -/
theorem sum_bounds {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < 7) :
    -2 ^ 54 ≤ (U.lin k).sum j ∧ (U.lin k).sum j < 2 ^ 55 := by
  obtain ⟨-, c1, c2⟩ := U.carW_eq h j (by omega)
  have hh := U.hi_bounds h (j := j) (by omega)
  have hl := U.lo_bounds h (j := j + 1) (by omega)
  unfold LIn.sum; omega

theorem car7_bounds {k : Nat} (h : U.Limbs k) : -4 ≤ (U.lin k).car 7 ∧ (U.lin k).car 7 ≤ 8 :=
  (U.carW_eq h 7 (by decide)).2

theorem d_word {N : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52) (k : Nat) (hN : U.nd k = word N)
    (hb : U.b1 k = decide (N < 0)) : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N := by
  unfold lin d LIn.bit
  simp only []
  rw [hN, hb, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num), word_toNat]
  by_cases h : N < 0 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem a_word {N : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52) (k : Nat) (hN : U.nc k = word N)
    (hb : U.b2 k = decide (N < 0)) : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N := by
  unfold lin a LIn.bit
  simp only []
  rw [hN, hb, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num), word_toNat]
  by_cases h : N < 0 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem u_word {N N' : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52) (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52)
    (he : 2 ∣ N + N') (k : Nat) (hN : U.nd k = word N) (hN' : U.nc k = word N') (hb : U.bias k = word (2 ^ 51)) :
    2 * ((U.lin k).u + 2 ^ 51) = N + N' := by
  unfold lin unb
  simp only []
  rw [hN, hN', hb, word_add]
  change 2 * ((sar _ 1 - _).toInt + 2 ^ 51) = _
  rw [sar_word (by omega) (by omega), word_sub, VG.Proof.Divstep52.word_toInt (by omega) (by omega)]
  omega

/-- A lane's number after the update, from the matrix's entries `N` (the lane's own) and `N'`
(its partner's), given that the low sum is divisible. -/
theorem lane_value {k : Nat} {N N' : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52)
    (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52) (he : 2 ∣ N + N') (hN : U.nd k = word N) (hN' : U.nc k = word N')
    (hb1 : U.b1 k = decide (N < 0)) (hb2 : U.b2 k = decide (N' < 0)) (hbias : U.bias k = word (2 ^ 51))
    (hdiv : (U.lin k).lo 0 % 2 ^ 52 = 0) :
    2 ^ 52 * (LIn.val8 (U.lin k).out - (2 ^ 52) ^ 7 * 2 ^ 51) =
      N * (LIn.val8 (fun j => ((U.x j k).toNat : Int)) - (2 ^ 52) ^ 7 * 2 ^ 51) +
      N' * (LIn.val8 (fun j => ((U.y j k).toNat : Int)) - (2 ^ 52) ^ 7 * 2 ^ 51) +
      ((U.t k).toNat : Int) * LIn.val8 (fun j => ((U.m j k).toNat : Int)) := by
  have v := (U.lin k).value hdiv (by rw [U.u_word h1 h2 h1' h2' he k hN hN' hbias, U.d_word h1 h2 k hN hb1,
    U.a_word h1' h2' k hN' hb2])
  rw [U.d_word h1 h2 k hN hb1, U.a_word h1' h2' k hN' hb2] at v
  exact v

end UIn

end VG.Proof.Weierstrass.X86_64.Inv52
