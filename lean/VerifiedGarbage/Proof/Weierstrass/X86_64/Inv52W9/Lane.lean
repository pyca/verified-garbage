module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52W9
import VerifiedGarbage.Proof.Divstep.Iter

/-!
# The P-521 IFMA inversion on x86-64: the lanes' update in eleven limbs, as integers

`Inv52`'s lane arithmetic (`LIn`, `UIn`) with eleven limbs: the limbs out (`UIn.outW11`, the top
one at limb 10), a lane's number (`V11`, the top limb biased by `2^51`), and the pass's invariant
(`PInv11`) carried through any number of passes (`PInv11.iter`); `Inv52`'s steps, matrices and
words are the same.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52W9

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Weierstrass.X86_64.Inv52 (LIn UIn MASK52 pp pp_lt pp_true_eq pp_false_eq hiPart_word loPart_word
  PIn Mtx own across own0 own1 own2 own3 across0 across1 across2 across3 nextMat nextState mtx_next
  abs_le_of_row run_g_zero repeat_nextState run_neg mat51_entries lowW_eq and_26 low_a low_b)
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Proof.Divstep52 (word_add word_sub word_toNat word_of_toNat word_shr sar_word word_and_low sar Mat Tracks
  mat run halfDelta)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)
local notation "word" => VG.Proof.Divstep52.word
local notation "DS" => VG.Proof.Divstep52.State

/-! ## One lane -/

namespace LIn11

variable (L : LIn)

/-- The limbs out: the top one is limb 10. -/
def out (j : Nat) : Int := if j < 10 then L.sum j % 2 ^ 52 else L.hi 10 - L.u + L.car 10

end LIn11

/-- Eleven limbs. -/
def val11 (f : Nat → Int) : Int :=
  f 0 + 2 ^ 52 * (f 1 + 2 ^ 52 * (f 2 + 2 ^ 52 * (f 3 + 2 ^ 52 * (f 4 + 2 ^ 52 * (f 5 + 2 ^ 52 * (f 6 +
    2 ^ 52 * (f 7 + 2 ^ 52 * (f 8 + 2 ^ 52 * (f 9 + 2 ^ 52 * f 10)))))))))

/-- `LIn.value` for eleven limbs. -/
theorem value11 (L : LIn) (hdiv : L.lo 0 % 2 ^ 52 = 0)
    (hu : 2 * (L.u + 2 ^ 51) = ((L.d : Int) - 2 ^ 52 * LIn.bit L.b1) + ((L.a : Int) - 2 ^ 52 * LIn.bit L.b2)) :
    2 ^ 52 * (val11 (LIn11.out L) - (2 ^ 52) ^ 10 * 2 ^ 51) =
      ((L.d : Int) - 2 ^ 52 * LIn.bit L.b1) * (val11 (fun j => L.x j) - (2 ^ 52) ^ 10 * 2 ^ 51) +
      ((L.a : Int) - 2 ^ 52 * LIn.bit L.b2) * (val11 (fun j => L.y j) - (2 ^ 52) ^ 10 * 2 ^ 51) +
      (L.t : Int) * val11 (fun j => L.m j) := by
  have c0 : L.lo 0 = 2 ^ 52 * L.car 0 := by
    simp only [LIn.car]; have := Int.emod_add_mul_ediv (L.lo 0) (2 ^ 52); omega
  have cs : ∀ j, L.sum j = L.sum j % 2 ^ 52 + 2 ^ 52 * L.car (j + 1) := fun j => by
    simp only [LIn.car]; exact (Int.emod_add_mul_ediv _ _).symm
  have o : ∀ j, j < 10 → LIn11.out L j = L.sum j % 2 ^ 52 := fun j hj => by simp only [LIn11.out, hj, ite_true]
  have o10 : LIn11.out L 10 = L.hi 10 - L.u + L.car 10 := by simp only [LIn11.out]; rfl
  have s : ∀ j, L.sum j = L.hi j + L.lo (j + 1) + L.car j := fun _ => rfl
  have l := L.lo_hi
  have cs0 := cs 0; have cs1 := cs 1; have cs2 := cs 2; have cs3 := cs 3; have cs4 := cs 4
  have cs5 := cs 5; have cs6 := cs 6; have cs7 := cs 7; have cs8 := cs 8; have cs9 := cs 9
  have s0 := s 0; have s1 := s 1; have s2 := s 2; have s3 := s 3; have s4 := s 4
  have s5 := s 5; have s6 := s 6; have s7 := s 7; have s8 := s 8; have s9 := s 9
  have l0 := l 0; have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
  have l6 := l 6; have l7 := l 7; have l8 := l 8; have l9 := l 9; have l10 := l 10
  simp only [val11, o 0 (by decide), o 1 (by decide), o 2 (by decide), o 3 (by decide), o 4 (by decide),
    o 5 (by decide), o 6 (by decide), o 7 (by decide), o 8 (by decide), o 9 (by decide), o10]
  have hWB : (2 : Int) ^ 52 = 2 * 2 ^ 51 := by norm_num
  clear o o10 s l cs hdiv
  generalize (2 : Int) ^ 52 = W at *
  generalize (2 : Int) ^ 51 = B at *
  linear_combination (-W) * cs0 - W ^ 2 * cs1 - W ^ 3 * cs2 - W ^ 4 * cs3 - W ^ 5 * cs4 - W ^ 6 * cs5 -
    W ^ 7 * cs6 - W ^ 8 * cs7 - W ^ 9 * cs8 - W ^ 10 * cs9 + W * s0 + W ^ 2 * s1 + W ^ 3 * s2 + W ^ 4 * s3 +
    W ^ 5 * s4 + W ^ 6 * s5 + W ^ 7 * s6 + W ^ 8 * s7 + W ^ 9 * s8 + W ^ 10 * s9 +
    l0 + W * l1 + W ^ 2 * l2 + W ^ 3 * l3 + W ^ 4 * l4 + W ^ 5 * l5 + W ^ 6 * l6 + W ^ 7 * l7 + W ^ 8 * l8 +
    W ^ 9 * l9 + W ^ 10 * l10 - c0 - W ^ 10 * B * hu - W ^ 10 * (L.u + B) * hWB

/-- A lane's number from its eleven limbs, the top one biased by `2^51`. -/
def V11 (l : Nat → BitVec 64) : Int := val11 (fun j => ((l j).toNat : Int)) - (2 ^ 52) ^ 10 * 2 ^ 51

/-- Eleven limbs below `2^52` holding `X`. -/
def Rep11 (l : Nat → BitVec 64) (X : Int) : Prop := (∀ j, j < 11 → (l j).toNat < 2 ^ 52) ∧ V11 l = X

/-! ## The update's limbs out -/

end VG.Proof.Weierstrass.X86_64.Inv52W9

namespace VG.Proof.Weierstrass.X86_64.Inv52.UIn

open VG.Proof.Weierstrass.X86_64.Inv52W9
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Proof.Divstep52 (word_add word_sub word_toNat word_shr sar_word word_and_low sar)
local notation "word" => VG.Proof.Divstep52.word

variable (U : UIn)

/-- The limbs out, the top one at limb 10. -/
def outW11 (j k : Nat) : BitVec 64 := if j < 10 then U.sumW j k &&& MASK52 else U.hiW 10 k - U.unb k + U.carW 10 k

/-- The limbs of lane `k`, its partner's and the modulus's are below `2^52`. -/
def Limbs11 (k : Nat) : Prop :=
  ∀ j, j < 11 → (U.x j k).toNat < 2 ^ 52 ∧ (U.y j k).toNat < 2 ^ 52 ∧ (U.m j k).toNat < 2 ^ 52

theorem Limbs11.limbs {U : UIn} {k : Nat} (h : U.Limbs11 k) : U.Limbs k := fun j hj => h j (by omega)

theorem hiW_eq11 {k : Nat} (h : U.Limbs11 k) {j : Nat} (hj : j < 11) : U.hiW j k = word ((U.lin k).hi j) := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  unfold UIn.hiW
  rw [hiPart_word, pp_true_eq (U.d_lt k) hx, pp_true_eq (U.a_lt k) hy, pp_true_eq (U.t_lt k) hm]
  unfold LIn.hi UIn.lin LIn.bit
  congr 1
  cases U.b1 k <;> cases U.b2 k <;> simp

theorem hi_bounds11 {k : Nat} (h : U.Limbs11 k) {j : Nat} (hj : j < 11) :
    -2 ^ 53 ≤ (U.lin k).hi j ∧ (U.lin k).hi j < 3 * 2 ^ 52 := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  have e1 := pp_true_eq (U.d_lt k) hx; have e2 := pp_true_eq (U.a_lt k) hy; have e3 := pp_true_eq (U.t_lt k) hm
  have p1 := pp_lt true (U.d k) (U.x j k); have p2 := pp_lt true (U.a k) (U.y j k)
  have p3 := pp_lt true (U.t k) (U.m j k)
  unfold LIn.hi UIn.lin LIn.bit
  simp only []
  rw [← e1, ← e2, ← e3]
  cases U.b1 k <;> cases U.b2 k <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem lo_eq11 {k : Nat} (h : U.Limbs11 k) {j : Nat} (hj : j < 11) :
    (U.lin k).lo j = pp false (U.d k) (U.x j k) + pp false (U.a k) (U.y j k) + pp false (U.t k) (U.m j k) := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  rw [pp_false_eq (U.d_lt k) hx, pp_false_eq (U.a_lt k) hy, pp_false_eq (U.t_lt k) hm]; rfl

theorem lo_bounds11 {k : Nat} (h : U.Limbs11 k) {j : Nat} (hj : j < 11) :
    0 ≤ (U.lin k).lo j ∧ (U.lin k).lo j < 3 * 2 ^ 52 := by
  rw [U.lo_eq11 h hj]
  have p1 := pp_lt false (U.d k) (U.x j k); have p2 := pp_lt false (U.a k) (U.y j k)
  have p3 := pp_lt false (U.t k) (U.m j k)
  omega

theorem carW_eq11 {k : Nat} (h : U.Limbs11 k) : ∀ j, j ≤ 10 →
    U.carW j k = word ((U.lin k).car j) ∧ -4 ≤ (U.lin k).car j ∧ (U.lin k).car j ≤ 8
  | 0, _ => by
    refine ⟨U.car0_eq h.limbs, ?_⟩
    have := U.lo_bounds11 h (j := 0) (by decide)
    simp only [LIn.car]; omega
  | j + 1, hj => by
    obtain ⟨ih, c1, c2⟩ := carW_eq11 h j (by omega)
    have hh := U.hi_bounds11 h (j := j) (by omega)
    have hl := U.lo_bounds11 h (j := j + 1) (by omega)
    have es : U.sumOf j k (U.carW j k) = word ((U.lin k).sum j) := by
      unfold UIn.sumOf
      rw [U.hiW_eq11 h (by omega), ih, loPart_word, LIn.sum, U.lo_eq11 h (by omega)]
      congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · show (U.sumOf j k (U.carW j k)).sshiftRight 52 = _
      rw [es]
      change sar _ 52 = _
      rw [sar_word (by unfold LIn.sum; omega) (by unfold LIn.sum; omega)]
      rfl
    · simp only [LIn.car]; omega
    · simp only [LIn.car]; omega

theorem sumW_eq11 {k : Nat} (h : U.Limbs11 k) {j : Nat} (hj : j < 10) : U.sumW j k = word ((U.lin k).sum j) := by
  obtain ⟨ih, -, -⟩ := U.carW_eq11 h j (by omega)
  unfold UIn.sumW UIn.sumOf
  rw [U.hiW_eq11 h (by omega), ih, loPart_word, LIn.sum, U.lo_eq11 h (by omega)]
  congr 1; ring

theorem outW11_eq {k : Nat} (h : U.Limbs11 k) {j : Nat} (hj : j < 11) :
    U.outW11 j k = word (LIn11.out (U.lin k) j) := by
  unfold outW11 LIn11.out
  by_cases h10 : j < 10
  · simp only [h10, ite_true]
    rw [U.sumW_eq11 h h10, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num)]
  · obtain rfl : j = 10 := by omega
    simp only [show ¬ (10 < 10) from by decide, ite_false]
    rw [U.hiW_eq11 h (by decide), (U.carW_eq11 h 10 (by decide)).1, ← VG.Proof.Divstep52.word_of_toInt (U.unb k),
      word_sub, word_add]
    rfl

theorem lane_value11 {k : Nat} {N N' : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52)
    (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52) (he : 2 ∣ N + N') (hN : U.nd k = word N) (hN' : U.nc k = word N')
    (hb1 : U.b1 k = decide (N < 0)) (hb2 : U.b2 k = decide (N' < 0)) (hbias : U.bias k = word (2 ^ 51))
    (hdiv : (U.lin k).lo 0 % 2 ^ 52 = 0) :
    2 ^ 52 * (val11 (LIn11.out (U.lin k)) - (2 ^ 52) ^ 10 * 2 ^ 51) =
      N * (val11 (fun j => ((U.x j k).toNat : Int)) - (2 ^ 52) ^ 10 * 2 ^ 51) +
      N' * (val11 (fun j => ((U.y j k).toNat : Int)) - (2 ^ 52) ^ 10 * 2 ^ 51) +
      ((U.t k).toNat : Int) * val11 (fun j => ((U.m j k).toNat : Int)) := by
  have v := value11 (U.lin k) hdiv (by rw [U.u_word h1 h2 h1' h2' he k hN hN' hbias, U.d_word h1 h2 k hN hb1,
    U.a_word h1' h2' k hN' hb2])
  rw [U.d_word h1 h2 k hN hb1, U.a_word h1' h2' k hN' hb2] at v
  exact v

theorem lo0_key11 {k : Nat} {N N' : Int} (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N') :
    ∃ c, N * V11 (fun j => U.x j k) + N' * V11 (fun j => U.y j k) +
      ((U.t k).toNat : Int) * val11 (fun j => ((U.m j k).toNat : Int)) = (U.lin k).lo 0 + 2 ^ 52 * c := by
  have l := (U.lin k).lo_hi 0
  rw [hd, ha] at l
  have dv : ∀ (f : Nat → Int) (b : Int), (2 : Int) ^ 52 ∣ b → (2 : Int) ^ 52 ∣ val11 f - b - f 0 := by
    intro f b hb
    obtain ⟨e, rfl⟩ := hb
    exact ⟨f 1 + 2 ^ 52 * (f 2 + 2 ^ 52 * (f 3 + 2 ^ 52 * (f 4 + 2 ^ 52 * (f 5 + 2 ^ 52 * (f 6 +
      2 ^ 52 * (f 7 + 2 ^ 52 * (f 8 + 2 ^ 52 * (f 9 + 2 ^ 52 * f 10)))))))) - e, by unfold val11; ring⟩
  have e1 := dv (fun j => ((U.x j k).toNat : Int)) ((2 ^ 52) ^ 10 * 2 ^ 51) ⟨(2 ^ 52) ^ 9 * 2 ^ 51, by ring⟩
  have e2 := dv (fun j => ((U.y j k).toNat : Int)) ((2 ^ 52) ^ 10 * 2 ^ 51) ⟨(2 ^ 52) ^ 9 * 2 ^ 51, by ring⟩
  have e3 := dv (fun j => ((U.m j k).toNat : Int)) 0 ⟨0, by ring⟩
  have key : (U.lin k).lo 0 = (N * V11 (fun j => U.x j k) + N' * V11 (fun j => U.y j k) +
      ((U.t k).toNat : Int) * val11 (fun j => ((U.m j k).toNat : Int))) -
      (N * (val11 (fun j => ((U.x j k).toNat : Int)) - (2 ^ 52) ^ 10 * 2 ^ 51 - (U.x 0 k).toNat) +
        N' * (val11 (fun j => ((U.y j k).toNat : Int)) - (2 ^ 52) ^ 10 * 2 ^ 51 - (U.y 0 k).toNat) +
        ((U.t k).toNat : Int) * (val11 (fun j => ((U.m j k).toNat : Int)) - 0 - (U.m 0 k).toNat)) -
      2 ^ 52 * (U.lin k).hi 0 := by
    unfold V11; simp only [UIn.lin] at l ⊢; linear_combination l
  obtain ⟨c1, h1⟩ := e1; obtain ⟨c2, h2⟩ := e2; obtain ⟨c3, h3⟩ := e3
  exact ⟨N * c1 + N' * c2 + (U.t k).toNat * c3 + (U.lin k).hi 0,
    by linear_combination -key + N * h1 + N' * h2 + ((U.t k).toNat : Int) * h3⟩

theorem lo0_dvd11 {k : Nat} {N N' : Int} (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N')
    (h : 2 ^ 52 ∣ N * V11 (fun j => U.x j k) + N' * V11 (fun j => U.y j k) +
      ((U.t k).toNat : Int) * val11 (fun j => ((U.m j k).toNat : Int))) :
    (U.lin k).lo 0 % 2 ^ 52 = 0 := by
  obtain ⟨c, hc⟩ := U.lo0_key11 hd ha
  rw [hc] at h
  apply Int.emod_eq_zero_of_dvd
  have := dvd_sub h (dvd_mul_right (2 ^ 52 : Int) c)
  simpa using this

theorem dvd_of_lo011 {k : Nat} {N N' : Int} (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N') (h : (U.lin k).lo 0 % 2 ^ 52 = 0) :
    2 ^ 52 ∣ N * V11 (fun j => U.x j k) + N' * V11 (fun j => U.y j k) +
      ((U.t k).toNat : Int) * val11 (fun j => ((U.m j k).toNat : Int)) := by
  obtain ⟨c, hc⟩ := U.lo0_key11 hd ha
  rw [hc]
  exact dvd_add (Int.dvd_of_emod_eq_zero h) (dvd_mul_right _ _)

theorem out_lt11 {k : Nat} {j : Nat} (hj : j < 10) :
    0 ≤ LIn11.out (U.lin k) j ∧ LIn11.out (U.lin k) j < 2 ^ 52 := by
  simp only [LIn11.out, hj, ite_true]; omega

/-- Lane `k` after the update holds `(N X + N' Y + t M) / 2^52`. -/
theorem lane_rep11 {k : Nat} {X Y R N N' : Int} (hx : Rep11 (fun j => U.x j k) X) (hy : Rep11 (fun j => U.y j k) Y)
    (hm : ∀ j, j < 11 → (U.m j k).toNat < 2 ^ 52) (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52)
    (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52) (he : 2 ∣ N + N') (hN : U.nd k = word N) (hN' : U.nc k = word N')
    (hb1 : U.b1 k = decide (N < 0)) (hb2 : U.b2 k = decide (N' < 0)) (hbias : U.bias k = word (2 ^ 51))
    (hR : 2 ^ 52 * R = N * X + N' * Y + ((U.t k).toNat : Int) * val11 (fun j => ((U.m j k).toNat : Int)))
    (r1 : -(2 ^ 52) ^ 10 * 2 ^ 51 ≤ R) (r2 : R < (2 ^ 52) ^ 10 * 2 ^ 51) :
    Rep11 (fun j => U.outW11 j k) R := by
  have hl : U.Limbs11 k := fun j hj => ⟨hx.1 j hj, hy.1 j hj, hm j hj⟩
  have hd := U.d_word h1 h2 k hN hb1
  have ha := U.a_word h1' h2' k hN' hb2
  have hdiv := U.lo0_dvd11 hd ha (by rw [hx.2, hy.2, ← hR]; exact dvd_mul_right _ _)
  have v := U.lane_value11 h1 h2 h1' h2' he hN hN' hb1 hb2 hbias hdiv
  have hX := hx.2; have hY := hy.2
  unfold V11 at hX hY
  rw [hX, hY, ← hR] at v
  have vo : val11 (LIn11.out (U.lin k)) - (2 ^ 52) ^ 10 * 2 ^ 51 = R :=
    mul_left_cancel₀ (show (2 : Int) ^ 52 ≠ 0 by norm_num) v
  have o := fun j (hj : j < 10) => U.out_lt11 (k := k) hj
  have o0 := o 0 (by decide); have o1 := o 1 (by decide); have o2 := o 2 (by decide)
  have o3 := o 3 (by decide); have o4 := o 4 (by decide); have o5 := o 5 (by decide); have o6 := o 6 (by decide)
  have o7 := o 7 (by decide); have o8 := o 8 (by decide); have o9 := o 9 (by decide)
  have o10 : 0 ≤ LIn11.out (U.lin k) 10 ∧ LIn11.out (U.lin k) 10 < 2 ^ 52 := by
    unfold val11 at vo; constructor <;> omega
  have hw : ∀ j, j < 11 → ((U.outW11 j k).toNat : Int) = LIn11.out (U.lin k) j := fun j hj => by
    rw [U.outW11_eq hl hj]
    by_cases h10 : j < 10
    · obtain ⟨a, b⟩ := o j h10; exact toNat_word_of a (by omega)
    · obtain rfl : j = 10 := by omega
      exact toNat_word_of o10.1 (by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · show (U.outW11 j k).toNat < 2 ^ 52
    have := hw j hj
    by_cases h10 : j < 10
    · have := o j h10; omega
    · obtain rfl : j = 10 := by omega
      omega
  · unfold V11 val11
    beta_reduce
    rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide), hw 4 (by decide),
      hw 5 (by decide), hw 6 (by decide), hw 7 (by decide), hw 8 (by decide), hw 9 (by decide), hw 10 (by decide)]
    unfold val11 at vo
    exact vo

end VG.Proof.Weierstrass.X86_64.Inv52.UIn

namespace VG.Proof.Weierstrass.X86_64.Inv52W9

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Weierstrass.X86_64.Inv52 (LIn UIn MASK52 pp pp_lt pp_true_eq pp_false_eq hiPart_word loPart_word
  PIn Mtx own across own0 own1 own2 own3 across0 across1 across2 across3 nextMat nextState mtx_next
  abs_le_of_row run_g_zero repeat_nextState run_neg mat51_entries lowW_eq and_26 low_a low_b)
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Proof.Divstep52 (word_add word_sub word_toNat word_of_toNat word_shr sar_word word_and_low sar Mat Tracks
  mat run halfDelta)
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)
local notation "word" => VG.Proof.Divstep52.word
local notation "DS" => VG.Proof.Divstep52.State


/-! ## The lanes after an update -/

/-- The update's constants, for eleven limbs. -/
def Consts11 (M : Int) (U : UIn) : Prop :=
  ∀ k, k < 4 → (∀ j, j < 11 → (U.m j k).toNat < 2 ^ 52) ∧ val11 (fun j => ((U.m j k).toNat : Int)) = M ∧
    U.bias k = word (2 ^ 51) ∧ (k < 2 → U.dev k = 0) ∧
    (2 ≤ k → U.dev k = BitVec.allOnes 64 ∧ (U.minv k).toNat % 2 ^ 52 * (U.m 0 k).toNat % 2 ^ 52 = 2 ^ 52 - 1)

/-- Lane `k` after the update, its partner `k'`. -/
theorem lane_ok {M : Int} {U : UIn} {T : Mat} (hC : Consts11 M U) (hT : Mtx U T) {X : Nat → Int}
    (hX : ∀ k, k < 4 → Rep11 (fun j => U.x j k) (X k)) {k : Nat} (hk : k < 4) {B : Int}
    (hB : |X k| ≤ B ∧ |X (sel4 177 k)| ≤ B) (hM : 0 ≤ M) (hBM : B + M < (2 ^ 52) ^ 10 * 2 ^ 51)
    (hfg : k < 2 → 2 ^ 52 ∣ own T k * X k + across T k * X (sel4 177 k)) :
    ∃ R, Rep11 (fun j => U.outW11 j k) R ∧
      2 ^ 52 * R = own T k * X k + across T k * X (sel4 177 k) + ((U.t k).toNat : Int) * M ∧
      |R| ≤ B + M ∧ (k < 2 → U.t k = 0) := by
  obtain ⟨hm, hv, hbias, hd0, hd1⟩ := hC k hk
  obtain ⟨a1, a2, a3, a4, e1, e2, ⟨r1, r2⟩, hk'⟩ := hT
  obtain ⟨hnd, hnc, hb1, hb2⟩ := hk' k hk
  have hxk := hX k hk
  have hyk : Rep11 (fun j => U.y j k) (X (sel4 177 k)) := hX _ (VG.Proof.Weierstrass.X86_64.Inv52.sel177 k hk)
  have hl : U.Limbs11 k := fun j hj => ⟨hxk.1 j hj, hyk.1 j hj, hm j hj⟩
  have bo : (-2 ^ 52 ≤ own T k ∧ own T k < 2 ^ 52) ∧ (-2 ^ 52 ≤ across T k ∧ across T k < 2 ^ 52) ∧
      2 ∣ own T k + across T k ∧ |own T k| + |across T k| ≤ 2 ^ 52 := by
    unfold own across; split_ifs
    · exact ⟨a1, a2, e1, r1⟩
    · exact ⟨a4, a3, by rw [add_comm]; exact e2, by rw [add_comm]; exact r2⟩
  obtain ⟨⟨n1, n2⟩, ⟨n1', n2'⟩, ne, nr⟩ := bo
  have hd := U.d_word n1 n2 k hnd hb1
  have ha := U.a_word n1' n2' k hnc hb2
  have hdv : 2 ^ 52 ∣ own T k * X k + across T k * X (sel4 177 k) + ((U.t k).toNat : Int) * M := by
    by_cases h2 : k < 2
    · rw [U.t_zero (hd0 h2), show (0 : BitVec 64).toNat = 0 from rfl]; simpa using hfg h2
    · obtain ⟨hdev, hmv⟩ := hd1 (by omega)
      have := U.dvd_of_lo011 hd ha (U.lo0_dev hl.limbs hdev hmv)
      rwa [hxk.2, hyk.2, hv] at this
  obtain ⟨R, hR⟩ := hdv
  have ht := U.t_lt k
  have row := VG.Proof.Divstep52.abs_row_le nr hB.1 hB.2
  have hRb : |R| ≤ B + M := by
    have : |(2 : Int) ^ 52 * R| ≤ 2 ^ 52 * B + 2 ^ 52 * M := by
      rw [← hR]
      refine (abs_add_le _ _).trans ?_
      have : |((U.t k).toNat : Int) * M| ≤ 2 ^ 52 * M := by
        rw [abs_mul, abs_of_nonneg hM, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by omega) hM
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2 ^ 52)] at this
    nlinarith
  refine ⟨R, U.lane_rep11 hxk hyk hm n1 n2 n1' n2' ne hnd hnc hb1 hb2 hbias (by rw [hv]; exact hR.symm)
    (by have := abs_le.mp hRb; linarith [abs_nonneg (X k)]) (by have := abs_le.mp hRb; linarith),
    hR.symm, hRb, fun h2 => U.t_zero (hd0 h2)⟩

/-- The low three limbs of a lane. -/
theorem rep_low3 {l : Nat → BitVec 64} {X : Int} (h : Rep11 l X) :
    (2 : Int) ^ 156 ∣ X - ((l 0).toNat + 2 ^ 52 * (l 1).toNat + 2 ^ 104 * (l 2).toNat) := by
  rw [← h.2]
  unfold V11 val11
  exact ⟨(l 3).toNat + 2 ^ 52 * ((l 4).toNat + 2 ^ 52 * ((l 5).toNat + 2 ^ 52 * ((l 6).toNat +
    2 ^ 52 * ((l 7).toNat + 2 ^ 52 * ((l 8).toNat + 2 ^ 52 * ((l 9).toNat + 2 ^ 52 * (l 10).toNat)))))) -
    (2 ^ 52) ^ 7 * 2 ^ 51, by ring⟩

/-! ## The passes -/

/-- The next update's inputs, the limbs out of eleven. -/
def _root_.VG.Proof.Weierstrass.X86_64.Inv52.PIn.U'11 (P : PIn) : UIn :=
  ⟨P.U.outW11, P.U'.m, P.U'.nd, P.U'.nc, P.U'.b1, P.U'.b2, P.U'.minv, P.U'.dev, P.U'.bias⟩

/-- The next pass's words, eleven limbs. -/
def _root_.VG.Proof.Weierstrass.X86_64.Inv52.PIn.next11 (P : PIn) : PIn := ⟨P.U'11, P.next.f, P.next.g0, P.next.fh, P.next.gh, P.next.w⟩

/-- The words of the boundary: the low limbs out are `outW11`'s. -/
theorem outW_low {U : UIn} {j k : Nat} (hj : j < 3) : U.outW j k = U.outW11 j k := by
  unfold UIn.outW UIn.outW11
  simp only [show j < 7 from by omega, show j < 10 from by omega, ite_true]

/-- The next pass's words are those of the state after `51` steps, negated. -/
theorem next_ofState (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62)
    (hF : Rep11 (fun j => P.U.outW11 j 0) s.f) (hG : Rep11 (fun j => P.U.outW11 j 1) s.g) :
    P.next11.OfState ⟨(run halfDelta s 51).y, -(run halfDelta s 51).f, -(run halfDelta s 51).g⟩ := by
  obtain ⟨m1, m2, m3, m4, mc⟩ := P.steps_mat h ho hy
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩ := mat51_entries s
  obtain ⟨sf, sg⟩ := VG.Proof.Divstep52.mat_spec halfDelta s ho 51
  have lf := rep_low3 hF; have lg := rep_low3 hG
  rw [← outW_low (by decide), ← outW_low (by decide), ← outW_low (by decide)] at lf lg
  have fl : P.I.fl = word (-(run halfDelta s 51).f) := by
    show VG.Proof.Weierstrass.X86_64.Inv52.lowW P.I.a1 P.I.a2 (P.U.outW 0 0) (P.U.outW 0 1) (P.U.outW 1 0)
      (P.U.outW 1 1) (P.U.outW 2 0) (P.U.outW 2 1) = _
    rewrite [m1, m2, lowW_eq (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ lf lg]
    refine congrArg word ?_
    rw [show -2 * (mat halfDelta s 51).u * s.f + -2 * (mat halfDelta s 51).v * s.g =
      2 ^ 52 * (-(run halfDelta s 51).f) by linear_combination (2 : Int) * sf]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have gl : P.I.gl = word (-(run halfDelta s 51).g) := by
    show VG.Proof.Weierstrass.X86_64.Inv52.lowW P.I.a3 P.I.a4 (P.U.outW 0 0) (P.U.outW 0 1) (P.U.outW 1 0)
      (P.U.outW 1 1) (P.U.outW 2 0) (P.U.outW 2 1) = _
    rewrite [m3, m4, lowW_eq (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ lf lg]
    refine congrArg word ?_
    rw [show -2 * (mat halfDelta s 51).q * s.f + -2 * (mat halfDelta s 51).r * s.g =
      2 ^ 52 * (-(run halfDelta s 51).g) by linear_combination (2 : Int) * sg]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show P.I.fl &&& 0x3ffffff = _; rw [fl, and_26]
  · show P.I.gl &&& 0x3ffffff = _; rw [gl, and_26]
  · show P.I.fl >>> 26 = _; rw [fl]
  · show P.I.gl >>> 26 = _; rw [gl]
  · show (⟨(P.I.fl <<< 38) >>> 32, ((P.I.gl <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat), P.I.c⟩ :
      VG.Proof.Divstep52.Regs VG.Proof.Divstep52.Word) = _
    rw [fl, gl, low_a, low_b, mc]

/-- What holds before a pass (or the finish), for eleven limbs. -/
def PInv11 (M x c B : Int) (P : PIn) (s : DS) : Prop :=
  ∃ (X : Nat → Int) (T : Mat), Consts11 M P.U ∧ Mtx P.U T ∧ (∀ k, k < 4 → Rep11 (fun j => P.U.x j k) (X k)) ∧
    |X 0| ≤ M ∧ |X 1| ≤ M ∧ |X 2| ≤ B ∧ |X 3| ≤ B ∧
    2 ^ 52 * s.f = T.u * X 0 + T.v * X 1 ∧ 2 ^ 52 * s.g = T.q * X 0 + T.r * X 1 ∧
    Tracks M x c (X 0) (X 2) ∧ Tracks M x c (X 1) (X 3) ∧ P.OfState s ∧
    (x = 0 → X 1 = 0 ∧ M ∣ X 2 ∧ T.v = 0 ∧ T.q = 0)

/-- The lanes after the update. -/
theorem PInv11.lanes {M x c B : Int} {P : PIn} {s : DS} (h : PInv11 M x c B P s) (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hBM : B + M < (2 ^ 52) ^ 10 * 2 ^ 51) (hMM : M + M < (2 ^ 52) ^ 10 * 2 ^ 51) :
    ∃ D E, Rep11 (fun j => P.U.outW11 j 0) s.f ∧ Rep11 (fun j => P.U.outW11 j 1) s.g ∧
      Rep11 (fun j => P.U.outW11 j 2) D ∧ Rep11 (fun j => P.U.outW11 j 3) E ∧ |s.f| ≤ M ∧ |s.g| ≤ M ∧
      |D| ≤ B + M ∧ |E| ≤ B + M ∧ Tracks M x c s.f D ∧ Tracks M x c s.g E ∧ (x = 0 → s.g = 0 ∧ M ∣ D) := by
  obtain ⟨X, T, hC, hT, hX, b0, b1, b2, b3, hf, hg, td, te, -, hz⟩ := h
  have rows := hT.2.2.2.2.2.2.1
  have s0 : sel4 177 0 = 1 := by decide
  have s1 : sel4 177 1 = 0 := by decide
  have s2 : sel4 177 2 = 3 := by decide
  have s3 : sel4 177 3 = 2 := by decide
  have p0 : 0 < (2 : Int) ^ 52 := by norm_num
  obtain ⟨R0, h0, e0, -, t0⟩ := lane_ok hC hT hX (k := 0) (by decide) (B := M) ⟨b0, s0 ▸ b1⟩ hM hMM
    (fun _ => ⟨s.f, by rw [s0, own0, across0]; exact hf.symm⟩)
  obtain ⟨R1, h1, e1, -, t1⟩ := lane_ok hC hT hX (k := 1) (by decide) (B := M) ⟨b1, s1 ▸ b0⟩ hM hMM
    (fun _ => ⟨s.g, by rw [s1, own1, across1]; linear_combination -hg⟩)
  obtain ⟨D, h2, e2, d2, -⟩ := lane_ok hC hT hX (k := 2) (by decide) (B := B) ⟨b2, s2 ▸ b3⟩ hM hBM
    (fun h => absurd h (by decide))
  obtain ⟨E, h3, e3, d3, -⟩ := lane_ok hC hT hX (k := 3) (by decide) (B := B) ⟨b3, s3 ▸ b2⟩ hM hBM
    (fun h => absurd h (by decide))
  rw [t0 (by decide), show (0 : BitVec 64).toNat = 0 from rfl, s0] at e0
  rw [t1 (by decide), show (0 : BitVec 64).toNat = 0 from rfl, s1] at e1
  rw [s2] at e2; rw [s3] at e3
  rw [own0, across0] at e0; rw [own1, across1] at e1; rw [own2, across2] at e2; rw [own3, across3] at e3
  have r0 : R0 = s.f := mul_left_cancel₀ p0.ne' (by rw [e0, hf]; ring)
  have r1 : R1 = s.g := mul_left_cancel₀ p0.ne' (by rw [e1, hg]; ring)
  subst r0 r1
  refine ⟨D, E, h0, h1, h2, h3, abs_le_of_row rows.1 b0 b1 hf, abs_le_of_row rows.2 b0 b1 hg, d2, d3, ?_, ?_,
    fun hx => ?_⟩
  rotate_left 2
  · obtain ⟨z1, ⟨k2, hk2⟩, z3, z4⟩ := hz hx
    rw [z1, z4] at hg; rw [z3, hk2] at e2
    refine ⟨mul_left_cancel₀ p0.ne' (by rw [hg]; ring), ?_⟩
    exact VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul hMo 52 ⟨T.u * k2 + (P.U.t 2).toNat, by rw [e2]; ring⟩
  · exact Tracks.update (N := 52) (k := 52) (a := 1) hMo td te hf
      ⟨(P.U.t 2).toNat, by rw [e2]; ring⟩ ⟨0, by ring⟩
  · exact Tracks.update (N := 52) (k := 52) (a := 1) hMo td te hg
      ⟨(P.U.t 3).toNat, by rw [e3]; ring⟩ ⟨0, by ring⟩

theorem next11_m (P : PIn) : P.next11.U.m = P.U.m := rfl
theorem next11_bias (P : PIn) : P.next11.U.bias = P.U.bias := rfl
theorem next11_dev (P : PIn) : P.next11.U.dev = P.U.dev := rfl
theorem next11_minv (P : PIn) : P.next11.U.minv = P.U.minv := rfl
theorem next11_x (P : PIn) : P.next11.U.x = P.U.outW11 := rfl

theorem consts_next11 {M : Int} {P : PIn} (h : Consts11 M P.U) : Consts11 M P.next11.U := by
  unfold Consts11; rw [next11_m, next11_bias, next11_dev, next11_minv]; exact h

theorem mtx_next11 (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62) :
    Mtx P.next11.U (nextMat s) := by
  have m := mtx_next P h ho hy
  have e1 : P.next11.U.nd = P.U'.nd := rfl
  have e2 : P.next11.U.nc = P.U'.nc := rfl
  have e3 : P.next11.U.b1 = P.U'.b1 := rfl
  have e4 : P.next11.U.b2 = P.U'.b2 := rfl
  unfold Mtx at m ⊢
  rw [e1, e2, e3, e4]
  exact m

/-- A pass keeps the invariant, `d` and `e` growing by at most `M`. -/
theorem PInv11.next {M x c B : Int} {P : PIn} {s : DS} (h : PInv11 M x c B P s) (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hBM : B + M < (2 ^ 52) ^ 10 * 2 ^ 51) (hMM : M + M < (2 ^ 52) ^ 10 * 2 ^ 51) (ho : s.f % 2 = 1)
    (hy : |s.y| + 51 ≤ 2 ^ 62) : PInv11 M x c (B + M) P.next11 (nextState s) := by
  obtain ⟨D, E, h0, h1, h2, h3, bf, bg, bd, be, td, te, hz⟩ := h.lanes hM hMo hBM hMM
  obtain ⟨X, T, hC, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := h
  obtain ⟨sf, sg⟩ := VG.Proof.Divstep52.mat_spec halfDelta s ho 51
  refine ⟨fun k => [s.f, s.g, D, E].getD k 0, nextMat s, consts_next11 hC, mtx_next11 P hs ho hy, fun k hk => ?_, bf, bg, bd, be,
    ?_, ?_, td, te, next_ofState P hs ho hy h0 h1, fun hx => ?_⟩
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · show 2 ^ 52 * -(run halfDelta s 51).f = -2 * (mat halfDelta s 51).u * s.f + -2 * (mat halfDelta s 51).v * s.g
    linear_combination (-2 : Int) * sf
  · show 2 ^ 52 * -(run halfDelta s 51).g = -2 * (mat halfDelta s 51).q * s.f + -2 * (mat halfDelta s 51).r * s.g
    linear_combination (-2 : Int) * sg
  · obtain ⟨g0, dd⟩ := hz hx
    have m0 := (run_g_zero s g0 51).2
    refine ⟨g0, dd, ?_, ?_⟩
    · show -2 * (mat halfDelta s 51).v = 0; rw [m0]; rfl
    · show -2 * (mat halfDelta s 51).q = 0; rw [m0]; rfl

/-- `n` passes keep the invariant. -/
theorem PInv11.iter {M x c : Int} (hM : 0 ≤ M) (hMo : M % 2 = 1) (hMM : M + M < (2 ^ 52) ^ 10 * 2 ^ 51) :
    ∀ (n : Nat) {B : Int} {P : PIn} {s : DS}, PInv11 M x c B P s → s.f % 2 = 1 → |s.y| + 51 * n ≤ 2 ^ 62 →
      B + n * M < (2 ^ 52) ^ 10 * 2 ^ 51 →
      PInv11 M x c (B + n * M) (Nat.repeat PIn.next11 n P) (Nat.repeat nextState n s) ∧
        (Nat.repeat nextState n s).f % 2 = 1 ∧ |(Nat.repeat nextState n s).y| ≤ |s.y| + 51 * n
  | 0, B, P, s, h, ho, _, _ => ⟨by simp only [Nat.repeat, Nat.cast_zero, zero_mul, add_zero]; exact h, ho,
    by simp [Nat.repeat]⟩
  | n + 1, B, P, s, h, ho, hy, hb => by
    obtain ⟨ih, io, iy⟩ := PInv11.iter hM hMo hMM n h ho (by omega) (by push_cast at hb; nlinarith)
    have hy' : |(Nat.repeat nextState n s).y| + 51 ≤ 2 ^ 62 := by push_cast at hy; omega
    refine ⟨?_, ?_, ?_⟩
    · have := ih.next hM hMo (by push_cast at hb; linarith) hMM io hy'
      obtain e : B + ((n + 1 : Nat) : Int) * M = B + n * M + M := by push_cast; ring
      exact e ▸ this
    · show (-(run halfDelta (Nat.repeat nextState n s) 51).f) % 2 = 1
      have := VG.Proof.Divstep52.run_odd halfDelta _ io 51
      omega
    · rewrite [show Nat.repeat nextState (n + 1) s = nextState (Nat.repeat nextState n s) from rfl]
      have := VG.Proof.Divstep52.run_y_abs_le halfDelta (Nat.repeat nextState n s) 51
      simp only [nextState]; push_cast; omega

/-- 521-bit moduli: 1201 half-delta divsteps end in `g = 0` and `|f| = gcd`. -/
theorem halfDelta_521 {f g : Int} (hf : f % 2 = 1) (hg : 0 ≤ g) (hgf : g ≤ f) (hf2 : f ≤ 2 ^ 521)
    {n : Nat} (hn : 1201 ≤ n) :
    (run halfDelta (VG.Proof.Divstep52.start f g) n).g = 0 ∧
      (run halfDelta (VG.Proof.Divstep52.start f g) n).f.natAbs = Int.gcd f g := by
  have h := VG.Proof.Divstep.divsteps_1201 hf hg hgf hf2 hn
  have e := VG.Proof.Divstep52.run_toD (VG.Proof.Divstep52.start f g) n
  simp only [VG.Proof.Divstep52.State.toD, VG.Proof.Divstep52.start, mul_zero, zero_add] at e
  rw [← e] at h
  exact h

/-- After `n` passes of `51` steps from `(-m, -x)`, `1201` or more steps, `g = 0` and `f = ±gcd`. -/
theorem final_state_neg {M x : Int} (hMo : M % 2 = 1) (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM : M ≤ 2 ^ 521) {n : Nat}
    (hn : 1201 ≤ 51 * n) :
    (Nat.repeat nextState n (VG.Proof.Divstep52.start (-M) (-x))).g = 0 ∧
      (Nat.repeat nextState n (VG.Proof.Divstep52.start (-M) (-x))).f.natAbs = Int.gcd M x := by
  obtain ⟨σ, hσ, e⟩ := repeat_nextState (VG.Proof.Divstep52.start (-M) (-x)) (by show -M % 2 = 1; omega) n
  obtain ⟨hg, hf⟩ := halfDelta_521 hMo hx0 hxM hM hn
  rw [e]
  show (⟨_, _, σ * (VG.Proof.Divstep52.run halfDelta ⟨0, -M, -x⟩ (51 * n)).g⟩ : DS).g = 0 ∧
    (σ * (VG.Proof.Divstep52.run halfDelta ⟨0, -M, -x⟩ (51 * n)).f).natAbs = _
  rw [run_neg halfDelta 0 M x hMo]
  rcases hσ with rfl | rfl <;> simp [VG.Proof.Divstep52.start] at hg hf ⊢ <;> simp [hg, hf]

end VG.Proof.Weierstrass.X86_64.Inv52W9
