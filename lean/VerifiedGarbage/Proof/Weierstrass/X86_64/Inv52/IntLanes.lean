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

/-- A lane's number from its limbs, the top one biased by `2^51`. -/
def V (l : Nat → BitVec 64) : Int := LIn.val8 (fun j => ((l j).toNat : Int)) - (2 ^ 52) ^ 7 * 2 ^ 51

/-- Limbs below `2^52` holding `X`. -/
def Rep (l : Nat → BitVec 64) (X : Int) : Prop := (∀ j, j < 8 → (l j).toNat < 2 ^ 52) ∧ V l = X

theorem word_shr63 {A : Int} (h1 : -2 ^ 63 ≤ A) (h2 : A < 2 ^ 63) :
    word A >>> 63 = if A < 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := word_toNat A
  by_cases h : A < 0
  · simp only [h, ite_true, BitVec.toNat_ofNat]
    have : (word A).toNat = (A + 2 ^ 64).toNat := by omega
    omega
  · simp only [h, ite_false, BitVec.toNat_ofNat]
    omega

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

theorem lo0_key {k : Nat} {N N' : Int} (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N') :
    ∃ c, N * V (fun j => U.x j k) + N' * V (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.val8 (fun j => ((U.m j k).toNat : Int)) = (U.lin k).lo 0 + 2 ^ 52 * c := by
  have l := (U.lin k).lo_hi 0
  rw [hd, ha] at l
  have dv : ∀ (f : Nat → Int) (b : Int), (2 : Int) ^ 52 ∣ b → (2 : Int) ^ 52 ∣ LIn.val8 f - b - f 0 := by
    intro f b hb
    obtain ⟨e, rfl⟩ := hb
    exact ⟨f 1 + 2 ^ 52 * (f 2 + 2 ^ 52 * (f 3 + 2 ^ 52 * (f 4 + 2 ^ 52 * (f 5 + 2 ^ 52 * (f 6 +
      2 ^ 52 * f 7))))) - e, by unfold LIn.val8; ring⟩
  have e1 := dv (fun j => ((U.x j k).toNat : Int)) ((2 ^ 52) ^ 7 * 2 ^ 51) ⟨(2 ^ 52) ^ 6 * 2 ^ 51, by ring⟩
  have e2 := dv (fun j => ((U.y j k).toNat : Int)) ((2 ^ 52) ^ 7 * 2 ^ 51) ⟨(2 ^ 52) ^ 6 * 2 ^ 51, by ring⟩
  have e3 := dv (fun j => ((U.m j k).toNat : Int)) 0 ⟨0, by ring⟩
  have key : (U.lin k).lo 0 = (N * V (fun j => U.x j k) + N' * V (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.val8 (fun j => ((U.m j k).toNat : Int))) -
      (N * (LIn.val8 (fun j => ((U.x j k).toNat : Int)) - (2 ^ 52) ^ 7 * 2 ^ 51 - (U.x 0 k).toNat) +
        N' * (LIn.val8 (fun j => ((U.y j k).toNat : Int)) - (2 ^ 52) ^ 7 * 2 ^ 51 - (U.y 0 k).toNat) +
        ((U.t k).toNat : Int) * (LIn.val8 (fun j => ((U.m j k).toNat : Int)) - 0 - (U.m 0 k).toNat)) -
      2 ^ 52 * (U.lin k).hi 0 := by
    unfold V; simp only [lin] at l ⊢; linear_combination l
  obtain ⟨c1, h1⟩ := e1; obtain ⟨c2, h2⟩ := e2; obtain ⟨c3, h3⟩ := e3
  exact ⟨N * c1 + N' * c2 + (U.t k).toNat * c3 + (U.lin k).hi 0, by linear_combination -key + N * h1 + N' * h2 + ((U.t k).toNat : Int) * h3⟩

theorem lo0_dvd {k : Nat} {N N' : Int} (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N')
    (h : 2 ^ 52 ∣ N * V (fun j => U.x j k) + N' * V (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.val8 (fun j => ((U.m j k).toNat : Int))) :
    (U.lin k).lo 0 % 2 ^ 52 = 0 := by
  obtain ⟨c, hc⟩ := U.lo0_key hd ha
  rw [hc] at h
  apply Int.emod_eq_zero_of_dvd
  have := dvd_sub h (dvd_mul_right (2 ^ 52 : Int) c)
  simpa using this

theorem dvd_of_lo0 {k : Nat} {N N' : Int} (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N') (h : (U.lin k).lo 0 % 2 ^ 52 = 0) :
    2 ^ 52 ∣ N * V (fun j => U.x j k) + N' * V (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.val8 (fun j => ((U.m j k).toNat : Int)) := by
  obtain ⟨c, hc⟩ := U.lo0_key hd ha
  rw [hc]
  exact dvd_add (Int.dvd_of_emod_eq_zero h) (dvd_mul_right _ _)

theorem out_lt {k : Nat} {j : Nat} (hj : j < 7) :
    0 ≤ (U.lin k).out j ∧ (U.lin k).out j < 2 ^ 52 := by
  simp only [LIn.out, hj, ite_true]; omega

theorem toNat_word_of {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ 64) : ((word z).toNat : Int) = z := by
  rw [word_toNat]; exact Int.emod_eq_of_lt h0 h1

/-- Lane `k` after the update holds `(N X + N' Y + t M) / 2^52`. -/
theorem lane_rep {k : Nat} {X Y R N N' : Int} (hx : Rep (fun j => U.x j k) X) (hy : Rep (fun j => U.y j k) Y)
    (hm : ∀ j, j < 8 → (U.m j k).toNat < 2 ^ 52) (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52)
    (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52) (he : 2 ∣ N + N') (hN : U.nd k = word N) (hN' : U.nc k = word N')
    (hb1 : U.b1 k = decide (N < 0)) (hb2 : U.b2 k = decide (N' < 0)) (hbias : U.bias k = word (2 ^ 51))
    (hR : 2 ^ 52 * R = N * X + N' * Y + ((U.t k).toNat : Int) * LIn.val8 (fun j => ((U.m j k).toNat : Int)))
    (r1 : -(2 ^ 52) ^ 7 * 2 ^ 51 ≤ R) (r2 : R < (2 ^ 52) ^ 7 * 2 ^ 51) :
    Rep (fun j => U.outW j k) R := by
  have hl : U.Limbs k := fun j hj => ⟨hx.1 j hj, hy.1 j hj, hm j hj⟩
  have hd := U.d_word h1 h2 k hN hb1
  have ha := U.a_word h1' h2' k hN' hb2
  have hdiv := U.lo0_dvd hd ha (by rw [hx.2, hy.2, ← hR]; exact dvd_mul_right _ _)
  have v := U.lane_value h1 h2 h1' h2' he hN hN' hb1 hb2 hbias hdiv
  have hX := hx.2; have hY := hy.2
  unfold V at hX hY
  rw [hX, hY, ← hR] at v
  have vo : LIn.val8 (U.lin k).out - (2 ^ 52) ^ 7 * 2 ^ 51 = R := by
    have := mul_left_cancel₀ (show (2 : Int) ^ 52 ≠ 0 by norm_num) v; exact this
  have o := fun j (hj : j < 7) => U.out_lt (k := k) hj
  have o0 := o 0 (by decide); have o1 := o 1 (by decide); have o2 := o 2 (by decide)
  have o3 := o 3 (by decide); have o4 := o 4 (by decide); have o5 := o 5 (by decide); have o6 := o 6 (by decide)
  have o7 : 0 ≤ (U.lin k).out 7 ∧ (U.lin k).out 7 < 2 ^ 52 := by
    unfold LIn.val8 at vo; constructor <;> omega
  have hw : ∀ j, j < 8 → ((U.outW j k).toNat : Int) = (U.lin k).out j := fun j hj => by
    rw [U.outW_eq hl hj]
    by_cases h7 : j < 7
    · obtain ⟨a, b⟩ := o j h7; exact toNat_word_of a (by omega)
    · obtain rfl : j = 7 := by omega
      exact toNat_word_of o7.1 (by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · show (U.outW j k).toNat < 2 ^ 52
    have := hw j hj
    by_cases h7 : j < 7
    · have := o j h7; omega
    · obtain rfl : j = 7 := by omega
      omega
  · unfold V LIn.val8
    beta_reduce
    rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide),
      hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]
    unfold LIn.val8 at vo
    exact vo

theorem t_zero {k : Nat} (h : U.dev k = 0) : U.t k = 0 := by
  unfold t; rw [h]; exact BitVec.and_zero

theorem lo0_dev {k : Nat} (h : U.Limbs k) (hd : U.dev k = BitVec.allOnes 64)
    (hmv : (U.minv k).toNat % 2 ^ 52 * (U.m 0 k).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    (U.lin k).lo 0 % 2 ^ 52 = 0 := by
  obtain ⟨hx, hy, hm⟩ := h 0 (by decide)
  have hlow : (U.low k).toNat = (U.d k).toNat * (U.x 0 k).toNat % 2 ^ 52 + (U.a k).toNat * (U.y 0 k).toNat % 2 ^ 52 := by
    unfold low
    rw [mad52_toNat, mad52_toNat, show (0 : BitVec 64).toNat = 0 from rfl]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.mod_eq_of_lt (U.d_lt k), Nat.mod_eq_of_lt (U.a_lt k),
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    generalize (U.d k).toNat * (U.x 0 k).toNat = P1
    generalize (U.a k).toNat * (U.y 0 k).toNat = P2
    omega
  have ht : (U.t k).toNat = (U.low k).toNat % 2 ^ 52 * ((U.minv k).toNat % 2 ^ 52) % 2 ^ 52 := by
    unfold t; rw [hd, BitVec.and_allOnes, mad52_toNat, show (0 : BitVec 64).toNat = 0 from rfl]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [BitVec.toNat_and, show MASK52.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    generalize (U.low k).toNat % 2 ^ 52 * ((U.minv k).toNat % 2 ^ 52) = P
    omega
  unfold LIn.lo lin
  simp only []
  apply Int.emod_eq_zero_of_dvd
  rw [← Nat.cast_add, ← Nat.cast_add, ← hlow]
  generalize (U.low k).toNat = A at ht
  generalize (U.minv k).toNat % 2 ^ 52 = mv at ht hmv
  generalize (U.m 0 k).toNat = m0 at hmv
  generalize (U.t k).toNat = t at ht
  subst ht
  have e3 := Nat.mod_add_div A (2 ^ 52)
  have e1 := Nat.mod_add_div (A % 2 ^ 52 * mv) (2 ^ 52)
  have e2 := Nat.mod_add_div (mv * m0) (2 ^ 52)
  have e4 := Nat.mod_add_div (A % 2 ^ 52 * mv % 2 ^ 52 * m0) (2 ^ 52)
  rw [hmv] at e2
  generalize A % 2 ^ 52 * mv % 2 ^ 52 * m0 % 2 ^ 52 = r at e4 ⊢
  generalize A % 2 ^ 52 * mv % 2 ^ 52 = T at e1 e4
  generalize A % 2 ^ 52 = L at e1 e3
  zify at e1 e2 e3 e4
  rw [Nat.cast_sub (by norm_num)] at e2
  push_cast at e1 e2 e3 e4 ⊢
  exact ⟨A / 2 ^ 52 + L + L * (mv * m0 / 2 ^ 52 : Nat) - (L * mv / 2 ^ 52 : Nat) * m0 - (T * m0 / 2 ^ 52 : Nat), by
    push_cast; linear_combination -e3 + e4 + (m0 : Int) * e1 - (L : Int) * e2⟩


end UIn

end VG.Proof.Weierstrass.X86_64.Inv52
