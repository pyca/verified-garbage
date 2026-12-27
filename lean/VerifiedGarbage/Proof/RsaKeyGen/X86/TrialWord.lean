module

import VerifiedGarbage.Proof.RsaKeyGen.Trial32
import VerifiedGarbage.Proof.Mont.X86.Instr
public import Init.Data.BitVec.Basic

/-! # The carried whole-word trial reduction computes the mathematical quotient -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.Trial
open VG

def carry (a b : BitVec 32) : Bool := decide (2 ^ 32 ≤ a.toNat + b.toNat)

def carryWord (b : Bool) : BitVec 32 := (BitVec.ofBool b).setWidth 32

def quotient (h acc prime inv : BitVec 32) : BitVec 32 :=
  let lo := h + acc
  let q := BitVec.ofNat 32 (lo.toNat * inv.toNat)
  let prod := q.toNat * prime.toNat
  BitVec.ofNat 32 (prod / 2 ^ 32) + carryWord (carry h acc) +
    carryWord (carry (BitVec.ofNat 32 prod) lo)

theorem carryWord_toNat (b : Bool) : (carryWord b).toNat = b.toNat := by
  cases b <;> decide

theorem carry_toNat (a b : BitVec 32) : (carry a b).toNat = (a.toNat + b.toNat) / 2 ^ 32 := by
  have := a.isLt
  have := b.isLt
  unfold carry
  by_cases full : 2 ^ 32 ≤ a.toNat + b.toNat
  · rw [decide_eq_true full]
    change 1 = _
    omega_using [full]
  · rw [decide_eq_false full]
    change 0 = _
    omega_using [full]

theorem quotient_correct (h acc prime inv : BitVec 32)
    (primeLow : 3 ≤ prime.toNat) (primeHigh : prime.toNat ≤ 65537)
    (accBound : acc.toNat < 2 * prime.toNat)
    (inverse : (prime.toNat * inv.toNat + 1) % 2 ^ 32 = 0) :
    (quotient h acc prime inv).toNat =
      ((h.toNat + acc.toNat) + (h.toNat + acc.toNat) * inv.toNat % 2 ^ 32 * prime.toNat) / 2 ^ 32 := by
  have inputBound : h.toNat + acc.toNat < prime.toNat * 2 ^ 32 := by
    have := h.isLt
    omega
  have math := VG.Proof.RsaKeyGen.redc32_math inverse inputBound
  have qEq : (BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat =
      (h.toNat + acc.toNat) * inv.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mod_mul_mod]
  have lowBound : (BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat * prime.toNat % 2 ^ 32 < 2 ^ 32 :=
    Nat.mod_lt _ (by decide)
  have highLow := Nat.div_add_mod
    ((BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat * prime.toNat) (2 ^ 32)
  have input := Nat.div_add_mod (h.toNat + acc.toNat) (2 ^ 32)
  have addition := Nat.div_add_mod
    (((BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat * prime.toNat) % 2 ^ 32 +
      (h.toNat + acc.toNat) % 2 ^ 32) (2 ^ 32)
  unfold quotient
  rw [BitVec.toNat_add, BitVec.toNat_add, carryWord_toNat, carryWord_toNat,
    carry_toNat, carry_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [qEq] at highLow lowBound addition
  simp only [BitVec.toNat_ofNat, Nat.mod_mul_mod]
  simp only [Nat.mod_mul_mod] at highLow lowBound addition
  omega


/-- What `redc32` computes: the product's high word plus `1 + carry(X) -
[X mod 2^32 = 0]`, its low word's carry rewritten through the inverse. -/
def quotientZ (h acc prime inv : BitVec 32) : BitVec 32 :=
  let lo := h + acc
  let q := BitVec.ofNat 32 (lo.toNat * inv.toNat)
  BitVec.ofNat 32 (q.toNat * prime.toNat / 2 ^ 32) +
    (0 + 1 + carryWord (carry h acc) - 0 - carryWord (decide (lo.toNat < (1 : BitVec 32).toNat)))

/-- With `q = X (-s⁻¹)`, `q s + X mod 2^32` is a multiple of `2^32`, so the
low word's carry is exactly `X mod 2^32 ≠ 0`. -/
theorem quotientZ_eq (h acc prime inv : BitVec 32) (primePos : 1 ≤ prime.toNat)
    (inverse : (prime.toNat * inv.toNat + 1) % 2 ^ 32 = 0) :
    quotientZ h acc prime inv = quotient h acc prime inv := by
  have loBound := (h + acc).isLt
  have math := VG.Proof.RsaKeyGen.redc32_math (X := (h + acc).toNat) inverse
    (by have := Nat.mul_le_mul_right (2 ^ 32) primePos; omega)
  have qEq : (BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat = (h + acc).toNat * inv.toNat % 2 ^ 32 :=
    BitVec.toNat_ofNat _ _
  obtain ⟨P, hP⟩ : ∃ P, (BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat * prime.toNat = P := ⟨_, rfl⟩
  have divides : ((h + acc).toNat + P) % 2 ^ 32 = 0 := by rw [← hP, qEq]; exact math.1
  unfold quotientZ quotient
  simp only []
  rw [hP]
  by_cases zero : (h + acc).toNat = 0
  · have qZero : (BitVec.ofNat 32 ((h + acc).toNat * inv.toNat)).toNat = 0 := by
      rw [qEq, zero, Nat.zero_mul]
    have pZero : P = 0 := by rw [← hP, qZero, Nat.zero_mul]
    have c2 : carry (BitVec.ofNat 32 P) (h + acc) = false := by
      unfold carry; rw [pZero, zero]; decide
    have z : decide ((h + acc).toNat < (1 : BitVec 32).toNat) = true := by
      rw [zero]; decide
    rw [c2, z, pZero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, carryWord_toNat, BitVec.toNat_ofNat]
    cases carry h acc <;> decide
  · have c2 : carry (BitVec.ofNat 32 P) (h + acc) = true := by
      unfold carry
      rw [BitVec.toNat_ofNat]
      have := Nat.mod_lt P (show 0 < 2 ^ 32 by decide)
      apply decide_eq_true
      omega
    have z : decide ((h + acc).toNat < (1 : BitVec 32).toNat) = false := by
      apply decide_eq_false
      change ¬ (h + acc).toNat < 1
      omega
    rw [c2, z, show carryWord false = 0#32 from rfl, show carryWord true = 1 from rfl,
      show (0 : BitVec 32) = 0#32 from rfl, BitVec.sub_zero, BitVec.sub_zero, BitVec.zero_add]
    ac_rfl

end VG.Proof.RsaKeyGen.X86.Trial
