module

public import VerifiedGarbage.Proof.Weierstrass.FastNaf

/-! # A digit of width five beside one of width eight

Two scalars' digits for one position share a word of sixteen bits: its low byte is that of `u`'s digit of width eight, whose sign is
the lowest bit of the high byte, above which are the low seven bits of `v`'s digit of width five. -/

@[expose] public section

namespace VG.Proof.Weierstrass.FastNaf

/-- Byte `i` of the words: of the word of position `i / 2`. -/
def pbyte (u v i : Nat) : BitVec 8 :=
  if i % 2 = 0 then wbyte8 u i else byte 5 v (i / 2) <<< 1 ||| (wbyte8 u i &&& 1)

theorem wbyte_lo (k j : Nat) : wbyte8 k (2 * j) = byte 8 k j := by
  have e1 : (word8 k j).toNat = if negative 8 k j then 65536 - magnitude 8 k j else magnitude 8 k j := FastNaf8.word_toNat k j
  have l : magnitude 8 k j ≤ 127 := FastNaf8.magnitude_le k j
  have h0 := negative_magnitude_pos 8 k j
  apply BitVec.eq_of_toNat_eq
  rw [byte_toNat, wbyte8, Nat.mul_div_cancel_left j (by decide), Nat.mul_mod_right, BitVec.extractLsb'_toNat, e1]
  cases hn : negative 8 k j
  · simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.shiftRight_zero]; omega
  · have := h0 hn
    simp only [ite_true, Nat.mul_zero, Nat.shiftRight_zero]; omega

theorem wbyte_hi (k j : Nat) : decide (128 ≤ (wbyte8 k (2 * j + 1)).toNat) = negative 8 k j := by
  have e1 : (word8 k j).toNat = if negative 8 k j then 65536 - magnitude 8 k j else magnitude 8 k j := FastNaf8.word_toNat k j
  have l : magnitude 8 k j ≤ 127 := FastNaf8.magnitude_le k j
  have h0 := negative_magnitude_pos 8 k j
  rw [wbyte8, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, BitVec.extractLsb'_toNat, e1, Nat.shiftRight_eq_div_pow]
  cases hn : negative 8 k j
  · simp only [Bool.false_eq_true, ite_false]; exact decide_eq_false (by omega)
  · have := h0 hn
    simp only [ite_true]; exact decide_eq_true (by omega)

theorem pbyte_lo (u v j : Nat) : pbyte u v (2 * j) = byte 8 u j := by
  rw [pbyte, ite_eq_left (Nat.mul_mod_right 2 j), wbyte_lo]

theorem pack_bv : ∀ b < 256, ∀ s < 2, (BitVec.ofNat 8 b <<< 1 ||| BitVec.ofNat 8 s).toNat = 2 * (b % 128) + s := by decide +kernel

theorem pbyte_hi (u v j : Nat) : (pbyte u v (2 * j + 1)).toNat = 2 * ((byte 5 v j).toNat % 128) + if negative 8 u j then 1 else 0 := by
  have h2 : (wbyte8 u (2 * j + 1) &&& 1) = BitVec.ofNat 8 (if negative 8 u j then 1 else 0) := by
    have e1 : (word8 u j).toNat = if negative 8 u j then 65536 - magnitude 8 u j else magnitude 8 u j := FastNaf8.word_toNat u j
    have l : magnitude 8 u j ≤ 127 := FastNaf8.magnitude_le u j
    have h0 := negative_magnitude_pos 8 u j
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show BitVec.toNat (1 : BitVec 8) = 1 from rfl, Nat.and_one_is_mod, wbyte8, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
      BitVec.extractLsb'_toNat, e1, Nat.shiftRight_eq_div_pow]
    cases hn : negative 8 u j
    · simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]; omega
    · have := h0 hn
      simp only [ite_true, BitVec.toNat_ofNat]; omega
  rw [pbyte, ite_eq_right (by omega), h2, show (2 * j + 1) / 2 = j by omega]
  have := pack_bv (byte 5 v j).toNat (byte 5 v j).isLt (if negative 8 u j then 1 else 0) (by split <;> decide)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- `v`'s digit is zero if its seven bits are. -/
theorem byte5_mod (v j : Nat) : (byte 5 v j).toNat % 128 = 0 ↔ magnitude 5 v j = 0 := by
  have l : magnitude 5 v j ≤ 15 := Naf5.magnitude_le v j
  have h0 := negative_magnitude_pos 5 v j
  rw [byte_toNat]
  cases hn : negative 5 v j
  · simp only [Bool.false_eq_true, ite_false]; omega
  · have := h0 hn
    simp only [ite_true]; omega

/-- `v`'s digit, if it is not zero, from its seven bits. -/
theorem byte5_ok {v j : Nat} (h : magnitude 5 v j ≠ 0) : ∃ y i, (byte 5 v j).toNat % 128 = y ∧ (y < 16 ∨ 112 ≤ y ∧ y < 128) ∧ y % 2 = 1 ∧
    (if y < 64 then y else 128 - y) / 2 = i ∧ i < 8 ∧ magnitude 5 v j = 2 * i + 1 ∧ negative 5 v j = decide (64 ≤ y) := by
  have l : magnitude 5 v j ≤ 15 := Naf5.magnitude_le v j
  have h0 := negative_magnitude_pos 5 v j
  have o := (magnitude_odd_or_zero 5 v j).resolve_left h
  refine ⟨(byte 5 v j).toNat % 128, magnitude 5 v j / 2, rfl, ?_⟩
  rw [byte_toNat]
  cases hn : negative 5 v j
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨by omega, by omega, ?_, by omega, by omega, (decide_eq_false (by omega)).symm⟩
    split <;> omega
  · simp only [ite_true]
    have := h0 hn
    refine ⟨by omega, by omega, ?_, by omega, by omega, (decide_eq_true (by omega)).symm⟩
    split <;> omega

end VG.Proof.Weierstrass.FastNaf
