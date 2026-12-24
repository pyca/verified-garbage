module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaVec
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The IFMA inversion's update, lane by lane, as integers

Each lane of `update`'s output is `(d·x + a·y + T·m) / 2^52`, with the limbs' value `V8` less
the top limb's bias `2^51`. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Impl.Weierstrass.X86_64.InvIfma

theorem ofInt_sub64 (x y : Int) : BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- `vpmadd52luq`/`vpmadd52huq`'s quadword: the half of the product of the low 52 bits, added. -/
theorem mad52_eq (h : Bool) (c a b : BitVec 64) :
    mad52 h c a b = c + BitVec.ofInt 64 ((if h then a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) / 2 ^ 52
      else a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) % 2 ^ 52 : Nat) : Int) := by
  apply BitVec.eq_of_toNat_eq
  rw [mad52_toNat, BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- `sar 63`: the sign mask. -/
theorem sar63 (d : BitVec 64) : d.sshiftRight 63 = if d.toInt < 0 then -1 else 0 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have h1 := BitVec.toInt_lt (x := d); have h2 := BitVec.le_toInt (x := d)
  split
  · rename_i h
    rw [show (-1 : BitVec 64).toInt = -1 by decide]
    omega
  · rename_i h
    rw [show (0 : BitVec 64).toInt = 0 by decide]
    omega

/-- The low 52 bits of a signed `d` with `-2^52 ≤ d < 2^52`. -/
theorem low52 {d : BitVec 64} (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) :
    ((d.toNat % 2 ^ 52 : Nat) : Int) = d.toInt + (if d.toInt < 0 then 2 ^ 52 else 0) := by
  have e := BitVec.toInt_eq_toNat_bmod d
  rw [Int.bmod_def] at e
  have := d.isLt
  split at e <;> split <;> omega

/-- The high half of a product by a signed `d`, less `x` where `d` is negative. -/
theorem hi_signed {x d : BitVec 64} (hx : x.toNat < 2 ^ 52) (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) :
    ((d.toNat % 2 ^ 52 * (x.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int) - (if d.toInt < 0 then (x.toNat : Int) else 0) =
      x.toNat * d.toInt / 2 ^ 52 := by
  rw [Nat.mod_eq_of_lt hx, Int.natCast_ediv, Int.natCast_mul, low52 hd]
  push_cast
  split
  · rw [show (d.toInt + 4503599627370496) * (x.toNat : Int) = x.toNat * d.toInt + x.toNat * 4503599627370496 by ring,
      Int.add_mul_ediv_right _ _ (by decide), Int.add_sub_cancel]
  · rw [Int.add_zero, Int.mul_comm, Int.sub_zero]

/-- The low half of a product by a signed `d`. -/
theorem lo_signed {x d : BitVec 64} (hx : x.toNat < 2 ^ 52) (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) :
    ((d.toNat % 2 ^ 52 * (x.toNat % 2 ^ 52) % 2 ^ 52 : Nat) : Int) = x.toNat * d.toInt % 2 ^ 52 := by
  rw [Nat.mod_eq_of_lt hx, Int.natCast_emod, Int.natCast_mul, low52 hd]
  push_cast
  split
  · rw [show (d.toInt + 4503599627370496) * (x.toNat : Int) = x.toNat * d.toInt + x.toNat * 4503599627370496 by ring,
      Int.add_mul_emod_self_right]
  · rw [Int.add_zero, Int.mul_comm]

theorem and_mask {x d : BitVec 64} :
    x &&& d.sshiftRight 63 = BitVec.ofInt 64 (if d.toInt < 0 then (x.toNat : Int) else 0) := by
  rw [sar63]
  split
  · rw [show (-1 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp

/-- The high half of an unsigned product. -/
def hU (t m : BitVec 64) : Int := ((t.toNat % 2 ^ 52 * (m.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int)
/-- The low half of an unsigned product. -/
def lU (t m : BitVec 64) : Int := ((t.toNat % 2 ^ 52 * (m.toNat % 2 ^ 52) % 2 ^ 52 : Nat) : Int)

/-- A limb's sum, as an integer. -/
theorem lsum_int {x y x1 y1 d a : BitVec 64} (t m0 m1 : BitVec 64) (hx : x.toNat < 2 ^ 52) (hy : y.toNat < 2 ^ 52)
    (hx1 : x1.toNat < 2 ^ 52) (hy1 : y1.toNat < 2 ^ 52) (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52)
    (ha : -2 ^ 52 ≤ a.toInt ∧ a.toInt < 2 ^ 52) :
    lsum x y x1 y1 d a t m0 m1 (d.sshiftRight 63) (a.sshiftRight 63) =
      BitVec.ofInt 64 (x.toNat * d.toInt / 2 ^ 52 + y.toNat * a.toInt / 2 ^ 52 + hU t m0 +
        x1.toNat * d.toInt % 2 ^ 52 + y1.toNat * a.toInt % 2 ^ 52 + lU t m1) := by
  have e : lsum x y x1 y1 d a t m0 m1 (d.sshiftRight 63) (a.sshiftRight 63) = BitVec.ofInt 64
      (((0 + ((d.toNat % 2 ^ 52 * (x.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int) + hU t m0) +
          ((a.toNat % 2 ^ 52 * (y1.toNat % 2 ^ 52) % 2 ^ 52 : Nat) : Int)) +
        ((0 + ((a.toNat % 2 ^ 52 * (y.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int) +
          ((d.toNat % 2 ^ 52 * (x1.toNat % 2 ^ 52) % 2 ^ 52 : Nat) : Int)) + lU t m1) -
        ((if d.toInt < 0 then (x.toNat : Int) else 0) + (if a.toInt < 0 then (y.toNat : Int) else 0))) := by
    simp only [lsum, mad52_eq, and_mask, BitVec.ofInt_add, ofInt_sub64, hU, lU, ite_true, Bool.false_eq_true,
      ite_false]
    rfl
  rw [e]
  congr 1
  have h1 := hi_signed hx hd; have h2 := hi_signed hy ha
  have l1 := lo_signed hx1 hd; have l2 := lo_signed hy1 ha
  omega

/-- The top limb's sum, as an integer. -/
theorem ltop_int {x y d a : BitVec 64} (t m : BitVec 64) (hx : x.toNat < 2 ^ 52) (hy : y.toNat < 2 ^ 52)
    (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) (ha : -2 ^ 52 ≤ a.toInt ∧ a.toInt < 2 ^ 52) :
    ltop x y d a t m (d.sshiftRight 63) (a.sshiftRight 63) =
      BitVec.ofInt 64 (x.toNat * d.toInt / 2 ^ 52 + y.toNat * a.toInt / 2 ^ 52 + hU t m) := by
  have e : ltop x y d a t m (d.sshiftRight 63) (a.sshiftRight 63) = BitVec.ofInt 64
      ((0 + ((d.toNat % 2 ^ 52 * (x.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int) + hU t m) +
        (0 + ((a.toNat % 2 ^ 52 * (y.toNat % 2 ^ 52) / 2 ^ 52 : Nat) : Int)) -
        ((if d.toInt < 0 then (x.toNat : Int) else 0) + (if a.toInt < 0 then (y.toNat : Int) else 0))) := by
    simp only [ltop, mad52_eq, and_mask, BitVec.ofInt_add, ofInt_sub64, hU, ite_true]
    rfl
  rw [e]
  congr 1
  have h1 := hi_signed hx hd; have h2 := hi_signed hy ha
  omega

/-- `sar 52` of a 64-bit integer. -/
theorem sar52 {S : Int} (h1 : -2 ^ 63 ≤ S) (h2 : S < 2 ^ 63) :
    (BitVec.ofInt 64 S).sshiftRight 52 = BitVec.ofInt 64 (S / 2 ^ 52) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  push_cast; rfl

/-- The low 52 bits of a 64-bit integer. -/
theorem and52 (S : Int) : (BitVec.ofInt 64 S &&& 0xFFFFFFFFFFFFF).toNat = (S % 2 ^ 52).toNat := by
  rw [BitVec.toNat_and, show (0xFFFFFFFFFFFFF : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofInt]
  push_cast
  omega

/-! ## A lane of the update, as integers -/

section
variable (x y m : Nat → BitVec 64) (d a t : BitVec 64) (U6 U c0 : Int)

/-- Limb `j`'s sum with carry `c`, as an integer. -/
def sI (j : Nat) (c : Int) : Int :=
  (x j).toNat * d.toInt / 2 ^ 52 + (y j).toNat * a.toInt / 2 ^ 52 + hU t (m j) +
    (x (j + 1)).toNat * d.toInt % 2 ^ 52 + (y (j + 1)).toNat * a.toInt % 2 ^ 52 + lU t (m (j + 1)) + c -
    (if j = 6 then U6 else 0)

/-- The carry into limb `j`. -/
def cI : Nat → Int
  | 0 => c0
  | j + 1 => sI x y m d a t U6 j (cI j) / 2 ^ 52

/-- The top limb. -/
def topI : Int :=
  (x 7).toNat * d.toInt / 2 ^ 52 + (y 7).toNat * a.toInt / 2 ^ 52 + hU t (m 7) + cI x y m d a t U6 c0 7 - U

end

theorem hU_lt (t m : BitVec 64) : 0 ≤ hU t m ∧ hU t m < 2 ^ 52 := by
  have ht := Nat.mod_lt t.toNat (show 0 < 2 ^ 52 by decide)
  have hm := Nat.mod_lt m.toNat (show 0 < 2 ^ 52 by decide)
  have : t.toNat % 2 ^ 52 * (m.toNat % 2 ^ 52) / 2 ^ 52 < 2 ^ 52 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_le ht (Nat.le_of_lt hm) (by decide))
  unfold hU; omega

theorem lU_lt (t m : BitVec 64) : 0 ≤ lU t m ∧ lU t m < 2 ^ 52 := by
  have := Nat.mod_lt (t.toNat % 2 ^ 52 * (m.toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  unfold lU; omega

/-- A product of a limb and a matrix entry. -/
theorem prod_bnd {x d : BitVec 64} (hx : x.toNat < 2 ^ 52) (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) :
    -2 ^ 104 ≤ (x.toNat : Int) * d.toInt ∧ (x.toNat : Int) * d.toInt ≤ 2 ^ 104 := by
  have h0 : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
  have h1 : (x.toNat : Int) ≤ 2 ^ 52 := by omega
  have l := Int.mul_le_mul_of_nonneg_left hd.1 h0
  have u := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hd.2) h0
  omega

/-- A limb's sum with a small carry is small. -/
theorem sI_bnd {x y m : Nat → BitVec 64} {d a t : BitVec 64} {U6 : Int}
    (hx : ∀ j < 8, (x j).toNat < 2 ^ 52) (hy : ∀ j < 8, (y j).toNat < 2 ^ 52)
    (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) (ha : -2 ^ 52 ≤ a.toInt ∧ a.toInt < 2 ^ 52)
    (hU6 : 0 ≤ U6 ∧ U6 ≤ 2 ^ 51) {j : Nat} (hj : j < 7) {c : Int} (hc : -8 ≤ c ∧ c ≤ 8) :
    -2 ^ 55 ≤ sI x y m d a t U6 j c ∧ sI x y m d a t U6 j c ≤ 2 ^ 55 := by
  have := prod_bnd (hx j (by omega)) hd; have := prod_bnd (hy j (by omega)) ha
  have := prod_bnd (hx (j + 1) (by omega)) hd; have := prod_bnd (hy (j + 1) (by omega)) ha
  have := hU_lt t (m j); have := lU_lt t (m (j + 1))
  unfold sI
  split <;> omega

/-- The carries stay small. -/
theorem cI_bnd {x y m : Nat → BitVec 64} {d a t : BitVec 64} {U6 c0 : Int}
    (hx : ∀ j < 8, (x j).toNat < 2 ^ 52) (hy : ∀ j < 8, (y j).toNat < 2 ^ 52)
    (hd : -2 ^ 52 ≤ d.toInt ∧ d.toInt < 2 ^ 52) (ha : -2 ^ 52 ≤ a.toInt ∧ a.toInt < 2 ^ 52)
    (hU6 : 0 ≤ U6 ∧ U6 ≤ 2 ^ 51) (hc0 : 0 ≤ c0 ∧ c0 ≤ 2) :
    ∀ j < 8, -8 ≤ cI x y m d a t U6 c0 j ∧ cI x y m d a t U6 c0 j ≤ 8
  | 0, _ => by simp only [cI]; omega
  | j + 1, hj => by
    have := sI_bnd (m := m) (t := t) hx hy hd ha hU6 (j := j) (by omega)
      (cI_bnd (m := m) (t := t) hx hy hd ha hU6 hc0 j (by omega))
    simp only [cI]; omega

/-! ## The update's lane `k` as integers -/

/-- What a lane of the update needs of the registers before it. -/
structure LaneOk (s₀ : State) (k : Nat) (U6 U : Int) : Prop where
  x : ∀ j < 8, (xq s₀ k j).toNat < 2 ^ 52
  y : ∀ j < 8, (yq s₀ k j).toNat < 2 ^ 52
  d : -2 ^ 52 ≤ (rq s₀ k rD).toInt ∧ (rq s₀ k rD).toInt < 2 ^ 52
  a : -2 ^ 52 ≤ (rq s₀ k rA).toInt ∧ (rq s₀ k rA).toInt < 2 ^ 52
  md : rq s₀ k rMD = (rq s₀ k rD).sshiftRight 63
  ma : rq s₀ k rMA = (rq s₀ k rA).sshiftRight 63
  mask : rq s₀ k rMask = 0xFFFFFFFFFFFFF
  u6 : rq s₀ k rUnb6 = BitVec.ofInt 64 U6
  u6r : 0 ≤ U6 ∧ U6 ≤ 2 ^ 51
  u : rq s₀ k rUnb = BitVec.ofInt 64 U

section
variable {s₀ : State} {D k : Nat} {U6 U : Int} (h : LaneOk s₀ k U6 U)
include h

theorem sq_add {j : Nat} (hj : j < 7) (c : Int) :
    sq s₀ D k j + BitVec.ofInt 64 c = BitVec.ofInt 64
      (sI (xq s₀ k) (yq s₀ k) (mq s₀ D k) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) U6 j c) := by
  unfold sq sI
  rw [h.md, h.ma, lsum_int _ _ _ (h.x j (by omega)) (h.y j (by omega)) (h.x (j + 1) (by omega))
    (h.y (j + 1) (by omega)) h.d h.a]
  by_cases h6 : j = 6
  · simp only [h6, ↓reduceIte, h.u6, ← ofInt_sub64, ← BitVec.ofInt_add]
    congr 1; omega
  · simp only [h6, ↓reduceIte, sub0, ← BitVec.ofInt_add]
    congr 1; omega

/-- The first carry. -/
def c0I (s₀ : State) (k : Nat) : Int := ((lowq s₀ k).toNat / 2 ^ 52 : Nat)

theorem low_lt : (lowq s₀ k).toNat < 3 * 2 ^ 52 := by
  unfold lowq
  rw [mad52_toNat, mad52_toNat, h.mask]
  have := Nat.mod_lt ((rq s₀ k rD).toNat % 2 ^ 52 * ((xq s₀ k 0).toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  have := Nat.mod_lt ((rq s₀ k rA).toNat % 2 ^ 52 * ((yq s₀ k 0).toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  simp only [ite_false, Bool.false_eq_true, show (0xFFFFFFFFFFFFF : BitVec 64).toNat = 2 ^ 52 - 1 by decide]
  omega

theorem cq_eq : ∀ j < 8, cq s₀ D k j = BitVec.ofInt 64
    (cI (xq s₀ k) (yq s₀ k) (mq s₀ D k) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) U6 (c0I s₀ k) j)
  | 0, _ => by
    simp only [cq, cI, c0I]
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := low_lt h
    omega
  | j + 1, hj => by
    have bnd := cI_bnd (m := mq s₀ D k) (t := tq s₀ D k) h.x h.y h.d h.a h.u6r
      (c0 := c0I s₀ k) (by have := low_lt h; unfold c0I; omega) j (by omega)
    have sb := sI_bnd (m := mq s₀ D k) (t := tq s₀ D k) h.x h.y h.d h.a h.u6r (j := j) (by omega) bnd
    simp only [cq, cI]
    rw [cq_eq j (by omega), sq_add h (by omega), sar52 (by omega) (by omega)]

end

/-! ## The update's identity -/

theorem hU_lU (t m : BitVec 64) : 2 ^ 52 * hU t m + lU t m = ((t.toNat % 2 ^ 52 * (m.toNat % 2 ^ 52) : Nat) : Int) := by
  unfold hU lU
  have := Nat.div_add_mod (t.toNat % 2 ^ 52 * (m.toNat % 2 ^ 52)) (2 ^ 52)
  omega

section
variable (x y m : Nat → BitVec 64) (d a t : BitVec 64) (U6 U c0 : Int)

/-- Limb `j`'s products. -/
def pI (j : Nat) : Int :=
  (x j).toNat * d.toInt + (y j).toNat * a.toInt + ((t.toNat % 2 ^ 52 * ((m j).toNat % 2 ^ 52) : Nat) : Int)

theorem lane_id (hc0 : (x 0).toNat * d.toInt % 2 ^ 52 + (y 0).toNat * a.toInt % 2 ^ 52 + lU t (m 0) = 2 ^ 52 * c0) :
    2 ^ 52 * (sI x y m d a t U6 0 (cI x y m d a t U6 c0 0) % 2 ^ 52 +
      2 ^ 52 * (sI x y m d a t U6 1 (cI x y m d a t U6 c0 1) % 2 ^ 52) +
      (2 ^ 52) ^ 2 * (sI x y m d a t U6 2 (cI x y m d a t U6 c0 2) % 2 ^ 52) +
      (2 ^ 52) ^ 3 * (sI x y m d a t U6 3 (cI x y m d a t U6 c0 3) % 2 ^ 52) +
      (2 ^ 52) ^ 4 * (sI x y m d a t U6 4 (cI x y m d a t U6 c0 4) % 2 ^ 52) +
      (2 ^ 52) ^ 5 * (sI x y m d a t U6 5 (cI x y m d a t U6 c0 5) % 2 ^ 52) +
      (2 ^ 52) ^ 6 * (sI x y m d a t U6 6 (cI x y m d a t U6 c0 6) % 2 ^ 52) +
      (2 ^ 52) ^ 7 * topI x y m d a t U6 U c0) =
    pI x y m d a t 0 + 2 ^ 52 * pI x y m d a t 1 + (2 ^ 52) ^ 2 * pI x y m d a t 2 +
      (2 ^ 52) ^ 3 * pI x y m d a t 3 + (2 ^ 52) ^ 4 * pI x y m d a t 4 + (2 ^ 52) ^ 5 * pI x y m d a t 5 +
      (2 ^ 52) ^ 6 * pI x y m d a t 6 + (2 ^ 52) ^ 7 * pI x y m d a t 7 - (2 ^ 52) ^ 7 * U6 -
      (2 ^ 52) ^ 8 * U := by
  have q (j : Nat) := Int.emod_add_ediv_mul (sI x y m d a t U6 j (cI x y m d a t U6 c0 j)) (2 ^ 52)
  have px (j : Nat) := Int.emod_add_ediv_mul ((x j).toNat * d.toInt) (2 ^ 52)
  have py (j : Nat) := Int.emod_add_ediv_mul ((y j).toNat * a.toInt) (2 ^ 52)
  have pt (j : Nat) := hU_lU t (m j)
  have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5; have q6 := q 6
  have x0 := px 0; have x1 := px 1; have x2 := px 2; have x3 := px 3; have x4 := px 4; have x5 := px 5
  have x6 := px 6; have x7 := px 7
  have y0 := py 0; have y1 := py 1; have y2 := py 2; have y3 := py 3; have y4 := py 4; have y5 := py 5
  have y6 := py 6; have y7 := py 7
  have t0 := pt 0; have t1 := pt 1; have t2 := pt 2; have t3 := pt 3; have t4 := pt 4; have t5 := pt 5
  have t6 := pt 6; have t7 := pt 7
  clear q px py pt
  simp only [topI, pI, cI, sI, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, Int.sub_zero] at *
  generalize (2 : Int) ^ 52 = B at *
  linear_combination B * q0 + B ^ 2 * q1 + B ^ 3 * q2 + B ^ 4 * q3 + B ^ 5 * q4 + B ^ 6 * q5 + B ^ 7 * q6 -
    hc0 + x0 + B * x1 + B ^ 2 * x2 + B ^ 3 * x3 + B ^ 4 * x4 + B ^ 5 * x5 + B ^ 6 * x6 + B ^ 7 * x7 +
    y0 + B * y1 + B ^ 2 * y2 + B ^ 3 * y3 + B ^ 4 * y4 + B ^ 5 * y5 + B ^ 6 * y6 + B ^ 7 * y7 +
    t0 + B * t1 + B ^ 2 * t2 + B ^ 3 * t3 + B ^ 4 * t4 + B ^ 5 * t5 + B ^ 6 * t6 + B ^ 7 * t7

end

theorem t_mod (L : Nat) (i l : BitVec 64) (hl : l.toNat = 2 ^ 52 - 1 + L) :
    (mad52 false i l i).toNat % 2 ^ 52 = L * i.toNat % 2 ^ 52 := by
  rw [mad52_toNat]
  simp only [Bool.false_eq_true, ite_false, hl]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 52 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_mod,
    ← Nat.mul_mod, ← Nat.add_mod,
    show i.toNat + (2 ^ 52 - 1 + L) * i.toNat = L * i.toNat + 2 ^ 52 * i.toNat by
      rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]
      have : i.toNat ≤ 2 ^ 52 * i.toNat := Nat.le_mul_of_pos_left _ (by decide)
      omega,
    Nat.add_mul_mod_self_left]

/-! ## Limb `0`: `T` clears the low halves -/

section
variable {s₀ : State} {D k : Nat} {U6 U : Int} (h : LaneOk s₀ k U6 U)
include h

theorem low_eq : (lowq s₀ k).toNat = 2 ^ 52 - 1 +
    ((rq s₀ k rD).toNat % 2 ^ 52 * ((xq s₀ k 0).toNat % 2 ^ 52) % 2 ^ 52 +
      (rq s₀ k rA).toNat % 2 ^ 52 * ((yq s₀ k 0).toNat % 2 ^ 52) % 2 ^ 52) := by
  unfold lowq
  rw [mad52_toNat, mad52_toNat, h.mask]
  have := Nat.mod_lt ((rq s₀ k rD).toNat % 2 ^ 52 * ((xq s₀ k 0).toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  have := Nat.mod_lt ((rq s₀ k rA).toNat % 2 ^ 52 * ((yq s₀ k 0).toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  simp only [ite_false, Bool.false_eq_true, show (0xFFFFFFFFFFFFF : BitVec 64).toNat = 2 ^ 52 - 1 by decide]
  omega

theorem c0_ok (hm : ((mq s₀ D k 0).toNat * (iq s₀ D k).toNat + 1) % 2 ^ 52 = 0) :
    (xq s₀ k 0).toNat * (rq s₀ k rD).toInt % 2 ^ 52 + (yq s₀ k 0).toNat * (rq s₀ k rA).toInt % 2 ^ 52 +
      lU (tq s₀ D k) (mq s₀ D k 0) = 2 ^ 52 * c0I s₀ k := by
  have le := low_eq h
  rw [← lo_signed (h.x 0 (by decide)) h.d, ← lo_signed (h.y 0 (by decide)) h.a]
  generalize hA' : (rq s₀ k rD).toNat % 2 ^ 52 * ((xq s₀ k 0).toNat % 2 ^ 52) % 2 ^ 52 = A at le ⊢
  generalize hB' : (rq s₀ k rA).toNat % 2 ^ 52 * ((yq s₀ k 0).toNat % 2 ^ 52) % 2 ^ 52 = B at le ⊢
  have hA : A < 2 ^ 52 := by rw [← hA']; exact Nat.mod_lt _ (by decide)
  have hB : B < 2 ^ 52 := by rw [← hB']; exact Nat.mod_lt _ (by decide)
  have tm := t_mod (A + B) (iq s₀ D k) (lowq s₀ k) (by rw [le])
  unfold lU c0I tq
  rw [tm, ← Nat.mul_mod, le]
  have key : ((A + B) * (iq s₀ D k).toNat * (mq s₀ D k 0).toNat % 2 ^ 52 + (A + B)) % 2 ^ 52 = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (A + B) * (iq s₀ D k).toNat * (mq s₀ D k 0).toNat + (A + B) =
        (A + B) * ((mq s₀ D k 0).toNat * (iq s₀ D k).toNat + 1) by ring,
      Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod]
  generalize (A + B) * (iq s₀ D k).toNat * (mq s₀ D k 0).toNat = V at key ⊢
  omega

end

/-! ## A lane's value -/

/-- The value of eight limbs. -/
def V8 (z : Nat → Int) : Int :=
  z 0 + 2 ^ 52 * z 1 + (2 ^ 52) ^ 2 * z 2 + (2 ^ 52) ^ 3 * z 3 + (2 ^ 52) ^ 4 * z 4 + (2 ^ 52) ^ 5 * z 5 +
    (2 ^ 52) ^ 6 * z 6 + (2 ^ 52) ^ 7 * z 7

section
variable {s₀ : State} {D k : Nat} {U6 U : Int} (h : LaneOk s₀ k U6 U)
include h

theorem oq_lo {j : Nat} (hj : j < 7) : ((oq s₀ D k j).toNat : Int) =
    sI (xq s₀ k) (yq s₀ k) (mq s₀ D k) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) U6 j
      (cI (xq s₀ k) (yq s₀ k) (mq s₀ D k) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) U6 (c0I s₀ k) j) % 2 ^ 52 := by
  simp only [oq, hj, ↓reduceIte]
  rw [h.mask, cq_eq h j (by omega), sq_add h hj, and52, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

theorem oq_top (hu : -2 ^ 54 ≤ U ∧ U ≤ 2 ^ 54) : (oq s₀ D k 7).toInt =
    topI (xq s₀ k) (yq s₀ k) (mq s₀ D k) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) U6 U (c0I s₀ k) := by
  have bnd := cI_bnd (m := mq s₀ D k) (t := tq s₀ D k) h.x h.y h.d h.a h.u6r
    (c0 := c0I s₀ k) (by have := low_lt h; unfold c0I; omega) 7 (by omega)
  have := prod_bnd (h.x 7 (by omega)) h.d; have := prod_bnd (h.y 7 (by omega)) h.a
  have := hU_lt (tq s₀ D k) (mq s₀ D k 7)
  simp only [oq, Nat.lt_irrefl, ↓reduceIte]
  rw [h.md, h.ma, ltop_int _ _ (h.x 7 (by omega)) (h.y 7 (by omega)) h.d h.a, h.u, cq_eq h 7 (by omega),
    ← ofInt_sub64, ← BitVec.ofInt_add, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  unfold topI
  omega

theorem lane_val (hm : ((mq s₀ D k 0).toNat * (iq s₀ D k).toNat + 1) % 2 ^ 52 = 0)
    (hu : -2 ^ 54 ≤ U ∧ U ≤ 2 ^ 54)
    (hU : 2 ^ 52 * U + U6 = 2 ^ 51 * ((rq s₀ k rD).toInt + (rq s₀ k rA).toInt) - 2 ^ 51 * 2 ^ 52) :
    2 ^ 52 * (V8 (fun j => if j < 7 then ((oq s₀ D k j).toNat : Int) else (oq s₀ D k 7).toInt) -
        2 ^ 51 * (2 ^ 52) ^ 7) =
      (rq s₀ k rD).toInt * (V8 (fun j => ((xq s₀ k j).toNat : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7) +
      (rq s₀ k rA).toInt * (V8 (fun j => ((yq s₀ k j).toNat : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7) +
      (((tq s₀ D k).toNat % 2 ^ 52 : Nat) : Int) * V8 (fun j => (((mq s₀ D k j).toNat % 2 ^ 52 : Nat) : Int)) := by
  have e := lane_id (xq s₀ k) (yq s₀ k) (mq s₀ D k) (rq s₀ k rD) (rq s₀ k rA) (tq s₀ D k) U6 U (c0I s₀ k)
    (c0_ok h hm)
  simp only [V8, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl]
  rw [oq_lo h (by decide), oq_lo h (by decide), oq_lo h (by decide), oq_lo h (by decide), oq_lo h (by decide),
    oq_lo h (by decide), oq_lo h (by decide), oq_top h hu]
  simp only [pI, Nat.cast_mul] at e
  linear_combination e - (2 ^ 52) ^ 7 * hU

end

end VG.Proof.Weierstrass.X86_64.IV
