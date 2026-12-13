module

public import VerifiedGarbage.Proof.Ed448.SignedComb
public import VerifiedGarbage.Proof.X448.BaseAdd
public import VerifiedGarbage.Proof.X448.BaseTable
import VerifiedGarbage.Proof.Framework.Omega

/-!
# edwards448: what a signed comb over `[1/2] B` computes

Untrusted and target-independent, and light, as `SignedComb.lean`: no Mathlib
algebra. Hamburg's signed comb of `n` combs of `t` teeth `s` bits apart, over
the `N = n t s` low bits `b_p` of the scalar `k`, read as the signs `2 b_p - 1`:
`Σ_p (2 b_p - 1) 2^p = 2 k - (2^N - 1)` for `k < 2^N`. Column `j` of comb `c`
holds the bits `p = (c t + i) s + j`, `i < t`. Its top tooth's bit (`top`) gives
the sign, and the others, each compared with it, the index (`idx`) of the
table's entry, `[(2^((t-1) s) + Σ_(i < t-1) (2 idx_i - 1) 2^(i s)) 2^(c t s) / 2] B`:
so the signed entry is `[Σ_(i < t) (2 b_(p_i) - 1) 2^(p_i) / 2] B`, halved
modulo the group's order, and no scalar needs recoding.

`hcomb`: from the affine start `C`, column `j` from `s - 1` down to `0` adds
comb `c`'s signed entry (`entry`) for `c` from `n - 1` down to `0` (`column`),
and every column but the last is followed by a doubling (`run`). With
`C = [(2^N - 1) / 2^s] B`, the result is `[k] B`.

That it agrees with the specification needs the group law and the order of
`B`: these are `Prop`s (`HCombOk`, `HCombUOk`), proved for each table in
`Proof/Ed448/HCombFacts.lean`.
-/

@[expose] public section

namespace VG.Proof.Ed448.HComb

open Spec.X448 (Fe)
open Spec.Ed448 (Point)
open VG.Proof.X448 (negAff)
open VG.Proof.Ed448 (double)
open VG.Proof.X448 (addPt basePt)

/-- Bit `p` of `k`. -/
def bit (k p : Nat) : Nat := k / 2 ^ p % 2

/-- Comb `c`'s top tooth's bit at column `j`, its entry's sign. -/
def top (t s k c j : Nat) : Nat := bit k ((c * t + (t - 1)) * s + j)

/-- The index of the teeth `i < m`: bit `i` is 1 exactly if tooth `i`'s bit is the top's. -/
def idxGo (t s k c j tp : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => idxGo t s k c j tp m + (1 - (bit k ((c * t + m) * s + j) ^^^ tp)) * 2 ^ m

/-- Comb `c`'s index at column `j`. -/
def idx (t s k c j : Nat) : Nat := idxGo t s k c j (top t s k c j) (t - 1)

/-- Comb `c`'s signed entry at column `j`, from the table `tbl c i`: negated if the top bit is 0. -/
def entry (tbl : Nat → Nat → Fe × Fe) (t s k c j : Nat) : Fe × Fe :=
  if top t s k c j = 1 then tbl c (idx t s k c j) else negAff (tbl c (idx t s k c j))

/-- Column `j`: the signed entries of the combs `c' < c`, from `c - 1` down, added to `p`. -/
def column (tbl : Nat → Nat → Fe × Fe) (t s k j : Nat) (p : Point) : Nat → Point
  | 0 => p
  | c + 1 => column tbl t s k j (addPt p (basePt (entry tbl t s k c j))) c

/-- The columns `j' < j`, from `j - 1` down, of `n` combs, each but the last followed by a doubling. -/
def run (tbl : Nat → Nat → Fe × Fe) (t n s k : Nat) (p : Point) : Nat → Point
  | 0 => p
  | 1 => column tbl t s k 0 p n
  | j + 2 => run tbl t n s k (double (column tbl t s k (j + 1) p n)) (j + 1)

/-- The comb: every column from the affine start `C`. -/
def hcomb (tbl : Nat → Nat → Fe × Fe) (t n s : Nat) (C : Fe × Fe) (k : Nat) : Point :=
  run tbl t n s k ⟨C.1, C.2, 1⟩ s

/-! ## Bounds -/

theorem bit_lt (k p : Nat) : bit k p < 2 := Nat.mod_lt _ (by decide)


theorem xnor_lt (b tp : Nat) (hb : b < 2) (ht : tp < 2) : 1 - (b ^^^ tp) < 2 := by
  rcases (show b = 0 ∨ b = 1 by omega_arith) with rfl | rfl <;>
    rcases (show tp = 0 ∨ tp = 1 by omega_arith) with rfl | rfl <;> decide

theorem idxGo_lt (t s k c j tp : Nat) (ht : tp < 2) : ∀ m, idxGo t s k c j tp m < 2 ^ m
  | 0 => by simp [idxGo]
  | m + 1 => by
    rw [idxGo, Nat.pow_succ]
    have h1 := idxGo_lt t s k c j tp ht m
    have h2 := xnor_lt _ _ (bit_lt k ((c * t + m) * s + j)) ht
    have h3 : (1 - (bit k ((c * t + m) * s + j) ^^^ tp)) * 2 ^ m ≤ 1 * 2 ^ m :=
      Nat.mul_le_mul_right _ (by omega_arith)
    omega_arith


theorem idx_lt (t s k c j : Nat) : idx t s k c j < 2 ^ (t - 1) :=
  idxGo_lt _ _ _ _ _ _ (bit_lt _ _) _


/-- The comb encodes `[k] B` for every scalar of 456 bits. -/
def HCombOk (tbl : Nat → Nat → Fe × Fe) (t n s : Nat) (C : Fe × Fe) : Prop :=
  ∀ k, Below456 k → Spec.Ed448.encodePoint (hcomb tbl t n s C k) =
    Spec.Ed448.encodePoint (Spec.Ed448.pointMul k Spec.Ed448.basePoint)

/-- X448 of the base point (RFC 7748 §6.2) is the u-coordinate `Y² / X²` (with `1 / 0 = 0`) of the
comb's point for the decoded scalar, whose bits from 448 up are zero. -/
def HCombUOk (tbl : Nat → Nat → Fe × Fe) (t n s : Nat) (C : Fe × Fe) : Prop :=
  ∀ kb : List Byte,
    (∀ b, 448 ≤ b → (Spec.X448.decodeScalar448 kb >>> b) &&& 1 = 0) ∧
    Spec.X448.x448 kb Spec.X448.basePoint = Spec.X448.encodeUCoordinate
      ((hcomb tbl t n s C (Spec.X448.decodeScalar448 kb)).Y *
        (hcomb tbl t n s C (Spec.X448.decodeScalar448 kb)).Y *
        Proof.X448.invert ((hcomb tbl t n s C (Spec.X448.decodeScalar448 kb)).X *
          (hcomb tbl t n s C (Spec.X448.decodeScalar448 kb)).X))

end VG.Proof.Ed448.HComb
