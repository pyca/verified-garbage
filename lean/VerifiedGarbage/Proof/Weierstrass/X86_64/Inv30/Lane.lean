module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import VerifiedGarbage.Proof.Framework.PowLit
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

-- separate module: the lane's arithmetic, with Mathlib's algebra, apart from the machine's steps.

/-!
# The P-384 AVX2 inversion on x86-64: one lane of the update

One lane of the update (`Impl.Weierstrass.X86_64.Inv30.piece`), first as
exact integers (`LIn`): its limbs `x`, the partner lane's `y`, the modulus's
`m`, the matrix's entries scaled to `2^60` and split as `n = lo + 2^30 hi`,
`n' = lo' + 2^30 hi'`, and `t = t₀ + 2^30 t₁`. Piece `p` adds the low products
of limb `p`, the high products of limb `p - 1` and `t`'s products to the carry
of the column before (`col`); its low 30 bits are limb `p - 2` of the result,
and the last column's carry is the top limb. When `t` makes the two low
columns divisible by `2^30`, the limbs out are `(n X + n' Y + t M) / 2^60`
(`LIn.value`).

Then as a 64-bit lane computes it (`LW`): products by `vpmuldq` (`mulS`, of
the low 32 bits as signed numbers) and `vpmuludq` (`mulU`), sums modulo
`2^64`, held `2^62` larger so that `vpsrlq` shifts them as signed numbers.
Where the lane's words are an `LIn`'s (`LW.Of`) and its columns fit
(`LIn.Fits`), column `p`'s word is `col p + 2^62` (`LW.sum_eq`), the limbs out
are the `LIn`'s (`LW.out_eq`, `LW.top_eq`), and the code's `t` makes the low
columns divisible (`t_word`, `t_clears`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open Finset

/-- The value of thirteen limbs of 30 bits (any integers). -/
def val (x : Nat → Int) : Int := ∑ j ∈ range 13, x j * (2 ^ 30) ^ j

/-- One lane's inputs. -/
structure LIn where
  x : Nat → Int
  y : Nat → Int
  m : Nat → Int
  lo : Int
  lo' : Int
  hi : Int
  hi' : Int
  t₀ : Int
  t₁ : Int

namespace LIn

variable (L : LIn)

/-- Limb `j` of `x`, zero from limb 13 on (as the code reads no limb 13). -/
def xs (j : Nat) : Int := if j < 13 then L.x j else 0
def ys (j : Nat) : Int := if j < 13 then L.y j else 0
def ms (j : Nat) : Int := if j < 13 then L.m j else 0

/-- `t`'s products into column `p`: `t₀ m_p + t₁ m_{p-1}`. -/
def tm (p : Nat) : Int := L.t₀ * L.ms p + (if p = 0 then 0 else L.t₁ * L.ms (p - 1))

/-- Column `p`'s products: limb `p`'s low products, limb `p - 1`'s high ones, and `t`'s. -/
def prod (p : Nat) : Int :=
  L.lo * L.xs p + L.lo' * L.ys p + L.tm p +
    (if p = 0 then 0 else L.hi * L.xs (p - 1) + L.hi' * L.ys (p - 1))

/-- Column `p`'s sum: its products and the carry of the column before. -/
def col : Nat → Int
  | 0 => L.prod 0
  | p + 1 => L.prod (p + 1) + col p / 2 ^ 30

/-- Limb `j` of the result: the low 30 bits of column `j + 2`, and column 13's carry for the top. -/
def out (j : Nat) : Int := if j < 12 then L.col (j + 2) % 2 ^ 30 else L.col 13 / 2 ^ 30

/-- The columns, with their carries, keep the value of the products. -/
theorem carry (n : Nat) :
    ∑ p ∈ range (n + 1), L.col p % 2 ^ 30 * (2 ^ 30) ^ p + L.col n / 2 ^ 30 * (2 ^ 30) ^ (n + 1) =
      ∑ p ∈ range (n + 1), L.prod p * (2 ^ 30) ^ p := by
  induction n with
  | zero =>
    have e := Int.mul_ediv_add_emod (L.prod 0) (2 ^ 30)
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, pow_one, col]
    linear_combination e
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun p => L.prod p * (2 ^ 30) ^ p)]
    have e := Int.mul_ediv_add_emod (L.col (n + 1)) (2 ^ 30)
    have hc : L.col (n + 1) = L.prod (n + 1) + L.col n / 2 ^ 30 := rfl
    generalize (2 : Int) ^ 30 = B at *
    linear_combination ih + B ^ (n + 1) * e + B ^ (n + 1) * hc

/-- The products' value is `n X + n' Y + t M`, with `n = lo + 2^30 hi`, … -/
theorem prods :
    ∑ p ∈ range 14, L.prod p * (2 ^ 30) ^ p =
      (L.lo + 2 ^ 30 * L.hi) * val L.x + (L.lo' + 2 ^ 30 * L.hi') * val L.y + (L.t₀ + 2 ^ 30 * L.t₁) * val L.m := by
  simp only [Nat.reduceLT, Nat.reduceEqDiff, sum_range_succ, sum_range_zero, val, prod, tm, xs, ys, ms, ↓reduceIte,
    Nat.add_one_sub_one]
  generalize (2 : Int) ^ 30 = B
  ring

/-- When the two low columns are divisible by `2^30`, the limbs out are `(n X + n' Y + t M) / 2^60`. -/
theorem value (h0 : L.col 0 % 2 ^ 30 = 0) (h1 : L.col 1 % 2 ^ 30 = 0) :
    (2 ^ 30) ^ 2 * val L.out =
      (L.lo + 2 ^ 30 * L.hi) * val L.x + (L.lo' + 2 ^ 30 * L.hi') * val L.y + (L.t₀ + 2 ^ 30 * L.t₁) * val L.m := by
  rw [← prods, ← L.carry 13]
  simp only [Nat.reduceLT, Nat.reduceAdd, sum_range_succ, sum_range_zero, val, out, h0, ↓reduceIte]
  rw [h1]
  generalize (2 : Int) ^ 30 = B
  ring

end LIn


/-! ## Words of integers -/

/-- The word of an integer, modulo `2^64`. -/
def wd (I : Int) : BitVec 64 := BitVec.ofInt 64 I

/-- The low 32 bits, which `vpmuldq` and `vpmuludq` read. -/
def lo32 (a : BitVec 64) : BitVec 32 := a.extractLsb' 0 32

/-- `vpmuldq` in a lane: the product of the low 32 bits as signed numbers. -/
def mulS (a b : BitVec 64) : BitVec 64 := (lo32 a).signExtend 64 * (lo32 b).signExtend 64

/-- `vpmuludq` in a lane: the product of the low 32 bits as unsigned numbers. -/
def mulU (a b : BitVec 64) : BitVec 64 := (lo32 a).setWidth 64 * (lo32 b).setWidth 64

theorem lo32_wd (a : Int) : lo32 (wd a) = BitVec.ofInt 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, wd, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

/-- A signed product of numbers of 32 bits, exact. -/
theorem mulS_of {a b : Int} {x y : BitVec 64} (hx : lo32 x = BitVec.ofInt 32 a) (hy : lo32 y = BitVec.ofInt 32 b)
    (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) : mulS x y = wd (a * b) := by
  rw [mulS, hx, hy]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_mul, BitVec.toInt_signExtend, BitVec.toInt_ofInt, wd]
  have e1 : a.bmod 4294967296 = a := Int.bmod_eq_of_le (by omega) (by omega)
  have e2 : b.bmod 4294967296 = b := Int.bmod_eq_of_le (by omega) (by omega)
  norm_num
  rw [e1, e2]

theorem add_wd (a b : Int) : wd a + wd b = wd (a + b) := by
  simp only [wd, BitVec.ofInt_add]

/-- The logical shift of a word of a number in `[0, 2^64)`. -/
theorem shr_wd {I : Int} (h0 : 0 ≤ I) (h1 : I < 2 ^ 64) : wd I >>> 30 = wd (I / 2 ^ 30) := by
  apply BitVec.eq_of_toNat_eq
  simp only [wd, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem mask_wd (I : Int) : wd I &&& wd (2 ^ 30 - 1) = wd (I % 2 ^ 30) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (wd (2 ^ 30 - 1)).toNat = 2 ^ 30 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  simp only [wd, BitVec.toNat_ofInt]
  omega

theorem zero_wd (I : Int) : wd I &&& wd 0 = wd 0 := by
  show _ &&& (0 : BitVec 64) = 0
  exact BitVec.and_zero

/-- An unsigned product: the low 32 bits of one word by a number of 32 bits. -/
theorem mulU_wd {I : Int} {k : Int} (hk : 0 ≤ k ∧ k < 2 ^ 32) :
    mulU (wd I) (wd k) = wd (I % 2 ^ 32 * k) := by
  rw [mulU, lo32_wd, lo32_wd]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofInt, wd]
  push_cast
  obtain ⟨a, ha, ha0, ha1⟩ : ∃ a, I % 4294967296 = a ∧ 0 ≤ a ∧ a < 4294967296 :=
    ⟨_, rfl, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have h1 : k % 4294967296 = k := Int.emod_eq_of_lt hk.1 (by omega)
  rw [ha, h1]
  have hak : a * k < 18446744073709551616 := by nlinarith
  rw [Int.emod_eq_of_lt (Int.mul_nonneg ha0 hk.1) hak, Int.toNat_mul ha0 hk.1,
    Nat.mod_eq_of_lt (show a.toNat < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show k.toNat < 18446744073709551616 by omega)]
  apply Nat.mod_eq_of_lt
  have : (a * k).toNat < 18446744073709551616 := by omega
  rwa [Int.toNat_mul ha0 hk.1] at this

/-! ## One lane -/

/-- One lane's words: its limbs, the partner's, the modulus's (each read by
its low 32 bits), the matrix's words, and the words of `t₀`, `t₁`. -/
structure LW where
  X : Nat → BitVec 64
  Y : Nat → BitVec 64
  M : Nat → BitVec 64
  LO : BitVec 64
  LO' : BitVec 64
  HI : BitVec 64
  HI' : BitVec 64
  T0 : BitVec 64
  T1 : BitVec 64

namespace LW

variable (W : LW)

/-- Column `p`'s products but the high products of limb `p - 1`: what piece `p` adds to them. -/
def pp (p : Nat) : BitVec 64 :=
  (if p < 13 then mulS (W.X p) W.LO + mulS (W.Y p) W.LO' else 0) +
    (if 1 ≤ p ∧ p < 13 then mulS W.T0 (W.M p) else 0) + (if 2 ≤ p then mulS W.T1 (W.M (p - 1)) else 0)

/-- Limb `p`'s high products, held `2^62 - 2^32` larger for the next column. -/
def nxt (p : Nat) : BitVec 64 := mulS (W.X p) W.HI + mulS (W.Y p) W.HI' + wd (2 ^ 62 - 2 ^ 32)

/-- Column `p`'s word: in columns 0 and 1 with `t`'s product by `m₀`, added after the code makes `t` from the column. -/
def sum : Nat → BitVec 64
  | 0 => W.pp 0 + wd (2 ^ 62) + mulS W.T0 (W.M 0)
  | 1 => sum 0 >>> 30 + (W.pp 1 + W.nxt 0) + mulS W.T1 (W.M 0)
  | p + 2 => sum (p + 1) >>> 30 + (W.pp (p + 2) + W.nxt (p + 1))

end LW

/-- An `LW` is an `LIn`'s: each word's low 32 bits are its number's. -/
structure LW.Of (W : LW) (L : LIn) : Prop where
  x : ∀ j < 13, lo32 (W.X j) = BitVec.ofInt 32 (L.x j)
  y : ∀ j < 13, lo32 (W.Y j) = BitVec.ofInt 32 (L.y j)
  m : ∀ j < 13, lo32 (W.M j) = BitVec.ofInt 32 (L.m j)
  lo : lo32 W.LO = BitVec.ofInt 32 L.lo
  lo' : lo32 W.LO' = BitVec.ofInt 32 L.lo'
  hi : lo32 W.HI = BitVec.ofInt 32 L.hi
  hi' : lo32 W.HI' = BitVec.ofInt 32 L.hi'
  t₀ : lo32 W.T0 = BitVec.ofInt 32 L.t₀
  t₁ : lo32 W.T1 = BitVec.ofInt 32 L.t₁

/-- Each number a multiplier of 32 bits. -/
def S32 (a : Int) : Prop := -2 ^ 31 ≤ a ∧ a < 2 ^ 31

/-- The lane's numbers are of 32 bits, and its columns `0 … 12` held `2^62` larger fit in a word. -/
structure LIn.Fits (L : LIn) : Prop where
  x : ∀ j < 13, S32 (L.x j)
  y : ∀ j < 13, S32 (L.y j)
  m : ∀ j < 13, S32 (L.m j)
  lo : S32 L.lo
  lo' : S32 L.lo'
  hi : S32 L.hi
  hi' : S32 L.hi'
  t₀ : S32 L.t₀
  t₁ : S32 L.t₁
  col : ∀ p < 13, 0 ≤ L.col p + 2 ^ 62 ∧ L.col p + 2 ^ 62 < 2 ^ 64
  col13 : 0 ≤ L.col 13 + 2 ^ 62 ∧ L.col 13 + 2 ^ 62 < 2 ^ 64
  top : S32 (L.col 13 / 2 ^ 30)

namespace LW

variable {W : LW} {L : LIn}

theorem pp_lo (h : W.Of L) (hf : L.Fits) {p : Nat} (h13 : p < 13) :
    mulS (W.X p) W.LO + mulS (W.Y p) W.LO' = wd (L.lo * L.xs p + L.lo' * L.ys p) := by
  rw [mulS_of (h.x p h13) h.lo (hf.x p h13) hf.lo, mulS_of (h.y p h13) h.lo' (hf.y p h13) hf.lo', add_wd,
    LIn.xs, LIn.ys, ite_eq_left h13, ite_eq_left h13, mul_comm L.lo, mul_comm L.lo']

theorem nxt_eq (h : W.Of L) (hf : L.Fits) {p : Nat} (h13 : p < 13) :
    W.nxt p = wd (L.hi * L.xs p + L.hi' * L.ys p + (2 ^ 62 - 2 ^ 32)) := by
  rw [nxt, mulS_of (h.x p h13) h.hi (hf.x p h13) hf.hi, mulS_of (h.y p h13) h.hi' (hf.y p h13) hf.hi', add_wd,
    add_wd, LIn.xs, LIn.ys, ite_eq_left h13, ite_eq_left h13, mul_comm L.hi, mul_comm L.hi']

/-- `t₀ m_p` and `t₁ m_{p-1}`, as the pieces add them. -/
theorem tm0 (h : W.Of L) (hf : L.Fits) {p : Nat} (h13 : p < 13) : mulS W.T0 (W.M p) = wd (L.t₀ * L.ms p) := by
  rw [mulS_of h.t₀ (h.m p h13) hf.t₀ (hf.m p h13), LIn.ms, ite_eq_left h13]

theorem tm1 (h : W.Of L) (hf : L.Fits) {p : Nat} (h13 : p < 13) : mulS W.T1 (W.M p) = wd (L.t₁ * L.ms p) := by
  rw [mulS_of h.t₁ (h.m p h13) hf.t₁ (hf.m p h13), LIn.ms, ite_eq_left h13]

/-- The shift of a column held `2^62` larger: its carry, held `2^32` larger. -/
theorem shr_col (hf : L.Fits) {p : Nat} (h13 : p < 13) :
    wd (L.col p + 2 ^ 62) >>> 30 = wd (L.col p / 2 ^ 30 + 2 ^ 32) := by
  rw [shr_wd (hf.col p h13).1 (hf.col p h13).2]
  congr 1
  rw [show (2 : Int) ^ 62 = 2 ^ 32 * 2 ^ 30 by norm_num, Int.add_mul_ediv_right _ _ (by norm_num)]

/-- Column `p`'s word is `col p + 2^62`. -/
theorem sum_eq (h : W.Of L) (hf : L.Fits) : ∀ p ≤ 13, W.sum p = wd (L.col p + 2 ^ 62)
  | 0, _ => by
    rw [sum, pp, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), pp_lo h hf (by omega),
      tm0 h hf (by omega)]
    simp only [add_wd, show (0 : BitVec 64) = wd 0 from rfl]
    congr 1
    simp only [LIn.col, LIn.prod, LIn.tm, ite_true]
    ring
  | 1, _ => by
    rw [sum, sum_eq h hf 0 (by omega), shr_col hf (by omega), pp, ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), pp_lo h hf (by omega), tm0 h hf (by omega), nxt_eq h hf (by omega),
      tm1 h hf (by omega)]
    simp only [add_wd, show (0 : BitVec 64) = wd 0 from rfl]
    congr 1
    simp only [LIn.col, LIn.prod, LIn.tm, Nat.sub_self, ↓reduceIte, Nat.reduceEqDiff]
    ring
  | p + 2, hp => by
    rw [sum, sum_eq h hf (p + 1) (by omega), shr_col hf (by omega), nxt_eq h hf (by omega)]
    have hpp : W.pp (p + 2) = wd (L.lo * L.xs (p + 2) + L.lo' * L.ys (p + 2) + L.tm (p + 2)) := by
      rw [pp, ite_eq_left (show 2 ≤ p + 2 by omega), show p + 2 - 1 = p + 1 by omega, tm1 h hf (by omega)]
      by_cases h13 : p + 2 < 13
      · rw [ite_eq_left h13, ite_eq_left ⟨by omega, h13⟩, pp_lo h hf h13, tm0 h hf h13, add_wd, add_wd, LIn.tm,
          ite_eq_right (by omega), show p + 2 - 1 = p + 1 by omega]
        congr 1; ring
      · rw [ite_eq_right h13, ite_eq_right (by omega), LIn.tm, ite_eq_right (by omega),
          show p + 2 - 1 = p + 1 by omega]
        simp only [LIn.xs, LIn.ys, LIn.ms, h13, ↓reduceIte, mul_zero, zero_add]
        rw [show (0 : BitVec 64) = wd 0 from rfl, add_wd, add_wd, zero_add, zero_add]
    rw [hpp]
    simp only [add_wd]
    congr 1
    have hc : L.col (p + 2) = L.prod (p + 2) + L.col (p + 1) / 2 ^ 30 := rfl
    rw [hc, LIn.prod, ite_eq_right (show ¬p + 2 = 0 by omega), show p + 2 - 1 = p + 1 by omega]
    ring

/-- The limbs out: the low 30 bits of columns `2 … 13`, and column 13's carry for the top. -/
theorem out_eq (h : W.Of L) (hf : L.Fits) {j : Nat} (hj : j < 12) :
    W.sum (j + 2) &&& wd (2 ^ 30 - 1) = wd (L.out j) := by
  rw [sum_eq h hf (j + 2) (by omega), mask_wd, LIn.out, ite_eq_left hj]
  congr 1
  rw [show (2 : Int) ^ 62 = 2 ^ 32 * 2 ^ 30 by norm_num, Int.add_mul_emod_self_right]

/-- The top limb: column 13's carry, held `2^32` larger, which the products read by its low 32 bits. -/
theorem top_eq (h : W.Of L) (hf : L.Fits) : lo32 (W.sum 13 >>> 30) = BitVec.ofInt 32 (L.out 12) := by
  rw [sum_eq h hf 13 (by omega), shr_wd hf.col13.1 hf.col13.2, lo32_wd, LIn.out, ite_eq_right (by omega),
    show (2 : Int) ^ 62 = 2 ^ 32 * 2 ^ 30 by norm_num, Int.add_mul_ediv_right _ _ (by norm_num)]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  rw [show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) by norm_num, Int.add_bmod_right]

/-- Column 0's word before `t₀ m₀` is added, from which the code makes `t₀`. -/
theorem pre0 (h : W.Of L) (hf : L.Fits) : W.pp 0 + wd (2 ^ 62) = wd (L.col 0 - L.t₀ * L.m 0 + 2 ^ 62) := by
  rw [pp, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), pp_lo h hf (by omega)]
  simp only [add_wd, show (0 : BitVec 64) = wd 0 from rfl]
  congr 1
  simp only [LIn.col, LIn.prod, LIn.tm, LIn.ms, ↓reduceIte, Nat.ofNat_pos]
  ring

/-- Column 1's word before `t₁ m₀` is added, from which the code makes `t₁`. -/
theorem pre1 (h : W.Of L) (hf : L.Fits) :
    W.sum 0 >>> 30 + (W.pp 1 + W.nxt 0) = wd (L.col 1 - L.t₁ * L.m 0 + 2 ^ 62) := by
  rw [sum_eq h hf 0 (by omega), shr_col hf (by omega), pp, ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega), pp_lo h hf (by omega), tm0 h hf (by omega), nxt_eq h hf (by omega)]
  simp only [add_wd, show (0 : BitVec 64) = wd 0 from rfl]
  congr 1
  simp only [LIn.col, LIn.prod, LIn.tm, LIn.ms, Nat.sub_self, ↓reduceIte, Nat.reduceEqDiff, Nat.ofNat_pos]
  ring

end LW

/-! ## The Montgomery factor -/

/-- `t` as the code makes it in the lanes of `d` and `e`: the column's low 32 bits by `-1/m mod 2^30`, its low 30 bits. -/
theorem t_word {q inv : Int} (hi : 0 ≤ inv ∧ inv < 2 ^ 30) :
    mulU (wd (q + 2 ^ 62)) (wd inv) &&& wd (2 ^ 30 - 1) = wd ((q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30) := by
  rw [mulU_wd ⟨hi.1, by omega⟩, mask_wd]

/-- And in the lanes of `f` and `g`, zero. -/
theorem t_word0 {q inv : Int} : mulU (wd (q + 2 ^ 62)) (wd inv) &&& wd 0 = wd 0 := by
  show _ &&& (0 : BitVec 64) = 0
  exact BitVec.and_zero

/-- That `t` makes the column divisible by `2^30`, for `inv m₀ = -1 mod 2^30`. -/
theorem t_clears {q inv m₀ : Int} (hm : inv * m₀ % 2 ^ 30 = 2 ^ 30 - 1) :
    (q + (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 * m₀) % 2 ^ 30 = 0 := by
  have h1 : (q + 2 ^ 62) % 2 ^ 32 ≡ q [ZMOD 2 ^ 30] := by
    have h' := (Int.mod_modEq (q + 2 ^ 62) (2 ^ 32)).of_dvd (show (2 : Int) ^ 30 ∣ 2 ^ 32 by norm_num)
    refine h'.trans ?_
    show (q + 2 ^ 62) % 2 ^ 30 = q % 2 ^ 30
    rw [show (2 : Int) ^ 62 = 2 ^ 32 * 2 ^ 30 by norm_num, Int.add_mul_emod_self_right]
  have h2 : (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 ≡ q * inv [ZMOD 2 ^ 30] :=
    (Int.mod_modEq _ _).trans (h1.mul_right _)
  have h3 : inv * m₀ ≡ -1 [ZMOD 2 ^ 30] := by
    show inv * m₀ % 2 ^ 30 = -1 % 2 ^ 30
    rw [hm]; norm_num
  have h4 : q + (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 * m₀ ≡ 0 [ZMOD 2 ^ 30] :=
    calc q + (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 * m₀ ≡ q + q * inv * m₀ [ZMOD 2 ^ 30] :=
          (h2.mul_right _).add_left _
      _ = q + q * (inv * m₀) := by ring
      _ ≡ q + q * -1 [ZMOD 2 ^ 30] := (h3.mul_left _).add_left _
      _ = 0 := by ring
  exact h4

/-! ## Bounds that make a lane fit -/

/-- Bounds on a lane's numbers: limbs `0 … 11` of 30 bits, signed top limbs
below `2^29` (the modulus's below `2^24`), the matrix's low halves and `t`'s
of 30 bits, and its high halves at most `2^30` in size. -/
structure LIn.Small (L : LIn) : Prop where
  x : ∀ j < 12, 0 ≤ L.x j ∧ L.x j < 2 ^ 30
  y : ∀ j < 12, 0 ≤ L.y j ∧ L.y j < 2 ^ 30
  m : ∀ j < 12, 0 ≤ L.m j ∧ L.m j < 2 ^ 30
  x12 : -2 ^ 29 < L.x 12 ∧ L.x 12 < 2 ^ 29
  y12 : -2 ^ 29 < L.y 12 ∧ L.y 12 < 2 ^ 29
  m12 : 0 ≤ L.m 12 ∧ L.m 12 < 2 ^ 24
  lo : 0 ≤ L.lo ∧ L.lo < 2 ^ 30
  lo' : 0 ≤ L.lo' ∧ L.lo' < 2 ^ 30
  hi : -2 ^ 30 ≤ L.hi ∧ L.hi ≤ 2 ^ 30
  hi' : -2 ^ 30 ≤ L.hi' ∧ L.hi' ≤ 2 ^ 30
  t₀ : 0 ≤ L.t₀ ∧ L.t₀ < 2 ^ 30
  t₁ : 0 ≤ L.t₁ ∧ L.t₁ < 2 ^ 30

namespace LIn

variable {L : LIn}

private theorem mul_nn {a b : Int} (ha : 0 ≤ a ∧ a < 2 ^ 30) (hb : 0 ≤ b ∧ b < 2 ^ 30) :
    0 ≤ a * b ∧ a * b ≤ 2 ^ 60 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  exact ⟨by positivity, by nlinarith⟩

private theorem mul_sg {a b : Int} (ha : 0 ≤ a ∧ a < 2 ^ 30) (hb : -2 ^ 29 < b ∧ b < 2 ^ 29) :
    -2 ^ 59 ≤ a * b ∧ a * b ≤ 2 ^ 59 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  exact ⟨by nlinarith, by nlinarith⟩

private theorem mul_hi {h b : Int} (hh : -2 ^ 30 ≤ h ∧ h ≤ 2 ^ 30) (hb : 0 ≤ b ∧ b < 2 ^ 30) :
    -2 ^ 60 ≤ h * b ∧ h * b ≤ 2 ^ 60 := by
  obtain ⟨h0, h1⟩ := hh; obtain ⟨b0, b1⟩ := hb
  exact ⟨by nlinarith, by nlinarith⟩

private theorem mul_hi12 {h b : Int} (hh : -2 ^ 30 ≤ h ∧ h ≤ 2 ^ 30) (hb : -2 ^ 29 < b ∧ b < 2 ^ 29) :
    -2 ^ 59 ≤ h * b ∧ h * b ≤ 2 ^ 59 := by
  obtain ⟨h0, h1⟩ := hh; obtain ⟨b0, b1⟩ := hb
  constructor <;> nlinarith

private theorem mul_m12 {a b : Int} (ha : 0 ≤ a ∧ a < 2 ^ 30) (hb : 0 ≤ b ∧ b < 2 ^ 24) :
    0 ≤ a * b ∧ a * b ≤ 2 ^ 54 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  exact ⟨by positivity, by nlinarith⟩

/-- Each column's products are between `-3·2^60` and `6·2^60`, and column 13's below `2^60 + 2^54` in size. -/
theorem prod_bound (hs : L.Small) (p : Nat) :
    -3 * 2 ^ 60 ≤ L.prod p ∧ L.prod p ≤ 6 * 2 ^ 60 ∧
      (13 ≤ p → -(2 ^ 60 + 2 ^ 54) ≤ L.prod p ∧ L.prod p ≤ 2 ^ 60 + 2 ^ 54) := by
  rcases Nat.lt_or_ge p 12 with hp | hp
  · have l0 := mul_nn hs.lo (hs.x p hp); have l1 := mul_nn hs.lo' (hs.y p hp)
    have t0 := mul_nn hs.t₀ (hs.m p hp)
    simp only [prod, tm, xs, ys, ms, show p < 13 by omega, ↓reduceIte]
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp only [↓reduceIte]; refine ⟨?_, ?_, fun h => absurd h (by omega)⟩ <;> linarith
    · have q : p - 1 < 12 := by omega
      have t1 := mul_nn hs.t₁ (hs.m _ q)
      have h0 := mul_hi hs.hi (hs.x _ q); have h1 := mul_hi hs.hi' (hs.y _ q)
      simp only [show p ≠ 0 by omega, show p - 1 < 13 by omega, ↓reduceIte]
      refine ⟨?_, ?_, fun h => absurd h (by omega)⟩ <;> linarith
  rcases Nat.lt_or_ge p 14 with hp' | hp'
  · rcases (show p = 12 ∨ p = 13 by omega) with rfl | rfl
    · have l0 := mul_sg hs.lo hs.x12; have l1 := mul_sg hs.lo' hs.y12
      have t0 := mul_m12 hs.t₀ hs.m12; have t1 := mul_nn hs.t₁ (hs.m 11 (by omega))
      have h0 := mul_hi hs.hi (hs.x 11 (by omega)); have h1 := mul_hi hs.hi' (hs.y 11 (by omega))
      simp only [prod, tm, xs, ys, ms, Nat.reduceLT, Nat.reduceEqDiff, Nat.add_one_sub_one, ↓reduceIte]
      refine ⟨?_, ?_, fun h => absurd h (by omega)⟩ <;> linarith
    · have t1 := mul_m12 hs.t₁ hs.m12
      have h0 := mul_hi12 hs.hi hs.x12; have h1 := mul_hi12 hs.hi' hs.y12
      simp only [prod, tm, xs, ys, ms, Nat.reduceLT, Nat.reduceEqDiff, Nat.add_one_sub_one, ↓reduceIte,
        mul_zero, zero_add, add_zero]
      refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> linarith
  · simp only [prod, tm, xs, ys, ms, show ¬p < 13 by omega, show ¬p - 1 < 13 by omega, show p ≠ 0 by omega,
      ↓reduceIte, mul_zero, add_zero]
    refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> norm_num

/-- Each column is between `-3·2^60 - 2^34` and `6·2^60 + 2^34`. -/
theorem col_bound (hs : L.Small) (p : Nat) : -3 * 2 ^ 60 - 2 ^ 34 ≤ L.col p ∧ L.col p ≤ 6 * 2 ^ 60 + 2 ^ 34 := by
  induction p with
  | zero =>
    obtain ⟨a, b, -⟩ := prod_bound hs 0
    simp only [col]; constructor <;> linarith
  | succ p ih =>
    obtain ⟨a, b, -⟩ := prod_bound hs (p + 1)
    have hc : L.col (p + 1) = L.prod (p + 1) + L.col p / 2 ^ 30 := rfl
    have hq : -(2 ^ 33) ≤ L.col p / 2 ^ 30 ∧ L.col p / 2 ^ 30 ≤ 2 ^ 33 := by
      obtain ⟨c0, c1⟩ := ih; norm_num at c0 c1 ⊢; omega
    rw [hc]; constructor <;> linarith [hq.1, hq.2]

/-- Bounds that make a lane fit. -/
theorem fits_of (hs : L.Small) : L.Fits := by
  have s30 : ∀ {a : Int}, 0 ≤ a ∧ a < 2 ^ 30 → S32 a := fun ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩
  have lim : ∀ {f : Nat → Int}, (∀ j < 12, 0 ≤ f j ∧ f j < 2 ^ 30) → (-2 ^ 31 ≤ f 12 ∧ f 12 < 2 ^ 31) →
      ∀ j < 13, S32 (f j) := fun h h12 j hj => by
    rcases Nat.lt_or_ge j 12 with h' | h'
    · exact s30 (h j h')
    · rw [show j = 12 by omega]; exact h12
  have cb : ∀ p, 0 ≤ L.col p + 2 ^ 62 ∧ L.col p + 2 ^ 62 < 2 ^ 64 := fun p => by
    obtain ⟨a, b⟩ := col_bound hs p; constructor <;> linarith
  have c13 : -(2 ^ 60 + 2 ^ 54 + 2 ^ 33) ≤ L.col 13 ∧ L.col 13 ≤ 2 ^ 60 + 2 ^ 54 + 2 ^ 33 := by
    obtain ⟨-, -, h⟩ := prod_bound hs 13
    obtain ⟨a, b⟩ := h (le_refl _)
    obtain ⟨c0, c1⟩ := col_bound hs 12
    have hc : L.col 13 = L.prod 13 + L.col 12 / 2 ^ 30 := rfl
    have hq : -(2 ^ 33) ≤ L.col 12 / 2 ^ 30 ∧ L.col 12 / 2 ^ 30 ≤ 2 ^ 33 := by
      norm_num at c0 c1 ⊢; omega
    rw [hc]; constructor <;> linarith [hq.1, hq.2]
  exact {
    x := lim hs.x ⟨by linarith [hs.x12.1], by linarith [hs.x12.2]⟩
    y := lim hs.y ⟨by linarith [hs.y12.1], by linarith [hs.y12.2]⟩
    m := lim hs.m ⟨by linarith [hs.m12.1], by linarith [hs.m12.2]⟩
    lo := s30 hs.lo, lo' := s30 hs.lo', t₀ := s30 hs.t₀, t₁ := s30 hs.t₁
    hi := ⟨by linarith [hs.hi.1], by linarith [hs.hi.2]⟩
    hi' := ⟨by linarith [hs.hi'.1], by linarith [hs.hi'.2]⟩
    col := fun p _ => cb p, col13 := cb 13
    top := by obtain ⟨c0, c1⟩ := c13; unfold S32; norm_num at c0 c1 ⊢; omega }

end LIn

/-- The number of a factor `t` the code made: its low 30 bits of the column's low 32 bits by `inv`. -/
theorem t_of {T : BitVec 64} {q inv t : Int} (hT : T = mulU (wd (q + 2 ^ 62)) (wd inv) &&& wd (2 ^ 30 - 1))
    (hi : 0 ≤ inv ∧ inv < 2 ^ 30) (hO : lo32 T = BitVec.ofInt 32 t) (ht : S32 t) :
    t = (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 := by
  rw [hT, t_word hi, lo32_wd] at hO
  have e := congrArg BitVec.toInt hO
  simp only [BitVec.toInt_ofInt] at e
  have x0 : 0 ≤ (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 := Int.emod_nonneg _ (by norm_num)
  have x1 : (q + 2 ^ 62) % 2 ^ 32 * inv % 2 ^ 30 < 2 ^ 30 := Int.emod_lt_of_pos _ (by norm_num)
  rw [Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega),
    Int.bmod_eq_of_le (by push_cast; obtain ⟨a, b⟩ := ht; omega) (by push_cast; obtain ⟨a, b⟩ := ht; omega)] at e
  exact e.symm

/-- In the lanes of `d` and `e`, the code's factors make the two low columns divisible by `2^30`. -/
theorem cols_div {W : LW} {L : LIn} (h : W.Of L) (hf : L.Fits) {inv : Int} (hi : 0 ≤ inv ∧ inv < 2 ^ 30)
    (hm : inv * L.m 0 % 2 ^ 30 = 2 ^ 30 - 1)
    (hT0 : W.T0 = mulU (W.pp 0 + wd (2 ^ 62)) (wd inv) &&& wd (2 ^ 30 - 1))
    (hT1 : W.T1 = mulU (W.sum 0 >>> 30 + (W.pp 1 + W.nxt 0)) (wd inv) &&& wd (2 ^ 30 - 1)) :
    L.col 0 % 2 ^ 30 = 0 ∧ L.col 1 % 2 ^ 30 = 0 := by
  rw [LW.pre0 h hf] at hT0
  rw [LW.pre1 h hf] at hT1
  have e0 := t_of hT0 hi h.t₀ hf.t₀
  have e1 := t_of hT1 hi h.t₁ hf.t₁
  have c0 := t_clears (q := L.col 0 - L.t₀ * L.m 0) hm
  have c1 := t_clears (q := L.col 1 - L.t₁ * L.m 0) hm
  rw [← e0, show L.col 0 - L.t₀ * L.m 0 + L.t₀ * L.m 0 = L.col 0 by ring] at c0
  rw [← e1, show L.col 1 - L.t₁ * L.m 0 + L.t₁ * L.m 0 = L.col 1 by ring] at c1
  exact ⟨c0, c1⟩

end VG.Proof.Weierstrass.X86_64.Inv30
