module

import VerifiedGarbage.Proof.Blowfish.AArch64.Lanes
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlKem.Encode

/-! ### `MlKem.AArch64.Cbd16.Byte`, which this module and modules that import it used -/

section

/-! # CBD2 byte arithmetic

The finite lemma checks every possible input byte with Lean's kernel.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Cbd16
open VG VG.Spec.MlKem

/-- The low or the high half-byte of `b`. -/
def nibble (b : BitVec 8) (high : Bool) : BitVec 8 :=
  if high then b >>> 4 else b &&& 0x0f#8

/-- The coefficient of the half-byte `f`. -/
def centre (f : Nat) : Nat := (cbdX f + 3329 - cbdY f) % 3329

theorem nibble_values : ∀ v < 256, ∀ h : Bool,
    (nibble (BitVec.ofNat 8 v) h).toNat < 16 ∧
    centre (nibble (BitVec.ofNat 8 v) h).toNat =
      (cbdX (v / if h then 16 else 1) + 3329 - cbdY (v / if h then 16 else 1)) % 3329 := by
  decide +kernel

end VG.Proof.MlKem.AArch64.Cbd16

end

end

/-! # CBD2 lane arithmetic and widening -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Cbd16
open VG VG.AArch64
open VG.Proof.Rc4.AArch64 (vbyte_map2 vbyte_and)

def broadcast (b : BitVec 8) : BitVec 128 := ofVBytes fun _ => b

def shiftBytes (n : Nat) (x : BitVec 128) : BitVec 128 :=
  VArr.b16.map2 (fun _ _ y => y >>> n) 0 x

theorem byte_low (x : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (x &&& broadcast 15) i = nibble (vbyte x i) false := by
  rw [vbyte_and, broadcast, vbyte_ofVBytes _ hi]
  rfl

theorem byte_high (x : BitVec 128) {i : Nat} (hi : i < 16) :
    vbyte (shiftBytes 4 x) i = nibble (vbyte x i) true := by
  rw [shiftBytes, vbyte_map2 _ _ _ hi]
  rfl

theorem half_bytes (x : BitVec 128) (k : Nat) :
    vhalf x k = vbyte x (2*k+1) ++ vbyte x (2*k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vhalf, vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and]
  by_cases h : i < 8
  · simp [h, show 8*(2*k)+i = 16*k+i by omega_using []]
  · simp [h, show i-8 < 8 by omega_using [hi], show 8*(2*k+1)+(i-8) = 16*k+i by omega_using [h]]

theorem half_zip_zero (x : BitVec 128) {k : Nat} (hk : k < 8) :
    (vhalf (VPermOp.eval .zip1 .b16 x 0) k).toNat = (vbyte x k).toNat ∧
    (vhalf (VPermOp.eval .zip2 .b16 x 0) k).toNat = (vbyte x (8+k)).toNat := by
  rw [half_bytes, half_bytes,
    VG.Proof.Blowfish.AArch64.vbyte_zip1 _ _ (by omega_using [hk]),
    VG.Proof.Blowfish.AArch64.vbyte_zip1 _ _ (by omega_using [hk]),
    VG.Proof.Blowfish.AArch64.vbyte_zip2 _ _ (by omega_using [hk]),
    VG.Proof.Blowfish.AArch64.vbyte_zip2 _ _ (by omega_using [hk])]
  simp only [show (2*k+1)%2 = 1 by omega_using [], show (2*k)%2 = 0 by omega_using [],
    show (2*k+1)/2 = k by omega_using [], show (2*k)/2 = k by omega_using [],
    ite_true, show ¬ (1 = 0) by decide, ite_false]
  constructor <;> rw [BitVec.toNat_append] <;> simp [vbyte]

/-- Interleaving the low and high nibbles preserves their coefficient order. -/
theorem byte_zip_nibbles (x : BitVec 128) {k : Nat} (hk : k < 16) :
    vbyte (VPermOp.eval .zip1 .b16 (x &&& broadcast 15)
      (shiftBytes 4 x)) k = nibble (vbyte x (k/2)) (k%2 != 0) ∧
    vbyte (VPermOp.eval .zip2 .b16 (x &&& broadcast 15)
      (shiftBytes 4 x)) k = nibble (vbyte x (8+k/2)) (k%2 != 0) := by
  rw [VG.Proof.Blowfish.AArch64.vbyte_zip1 _ _ hk,
    VG.Proof.Blowfish.AArch64.vbyte_zip2 _ _ hk]
  by_cases h : k%2 = 0
  · simp only [h, ite_true, bne_self_eq_false]
    exact ⟨byte_low x (by omega_using [hk]), byte_low x (by omega_using [hk])⟩
  · simp only [h, ite_false, show (k%2 != 0) = true from bne_iff_ne.mpr h]
    exact ⟨byte_high x (by omega_using [hk]), byte_high x (by omega_using [hk])⟩

end VG.Proof.MlKem.AArch64.Cbd16
