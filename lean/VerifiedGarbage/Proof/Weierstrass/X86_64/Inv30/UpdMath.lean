module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import VerifiedGarbage.Proof.Framework.PowLit

/-!
# The P-384 AVX2 inversion on x86-64: what the update computes, as integers

One lane of the update (`Impl.Weierstrass.X86_64.Inv30.piece`), as exact
integers: its limbs `x`, the partner lane's `y`, the modulus's `m`, the
matrix's entries scaled to `2^60` and split as `n = lo + 2^30 hi`,
`n' = lo' + 2^30 hi'`, and `t = t₀ + 2^30 t₁`. Piece `p` adds the low products
of limb `p`, the high products of limb `p - 1` (`next`) and `t`'s products to
the carry of the column before (`col`); its low 30 bits are limb `p - 2` of
the result, and the last column's carry is the top limb. When `t` makes the
two low columns divisible by `2^30`, the limbs out are
`(n X + n' Y + t M) / 2^60` (`value`), where `X`, `Y`, `M` are the limbs'
values (`val`). The machine's biased sums are the subject of another module.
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

end VG.Proof.Weierstrass.X86_64.Inv30
