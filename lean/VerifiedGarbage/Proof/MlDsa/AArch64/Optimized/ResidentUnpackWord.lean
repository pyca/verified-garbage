module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.GetElem

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
open VG VG.AArch64

private theorem toInt32 (x : BitVec 32) :
    x.toInt = if x.toNat < 2147483648 then (x.toNat : Int) else (x.toNat : Int)-4294967296 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> split <;> first | rfl | omega_arith

theorem signMask32 (d : BitVec 32) : d.sshiftRight 31 = if d.toNat < 2^31 then 0 else -1 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight,toInt32]
  have := d.isLt
  split
  · rw [show (0 : BitVec 32).toInt=0 by decide,Int.shiftRight_eq_div_pow]; omega_arith
  · rw [show (-1 : BitVec 32).toInt= -1 by decide,Int.shiftRight_eq_div_pow]; omega_arith

/-- Canonical coefficient correction used by the vector parser. -/
def unpackWord (b x : BitVec 32) : BitVec 32 :=
  let r := b-x
  if r.toNat ≤ (r+8380417#32).toNat then r else r+8380417#32

theorem unpackWord_toNat {b x : BitVec 32} (hb : b.toNat < 8380417) (hx : x.toNat < 8380417) :
    (unpackWord b x).toNat = (b.toNat+8380417-x.toNat)%8380417 := by
  dsimp only [unpackWord]
  by_cases h : b.toNat < x.toNat
  · rw [ite_eq_right (by bv_omega),Nat.mod_eq_of_lt (by omega_using [h])]
    bv_omega
  · have he : (b.toNat+8380417-x.toNat)%8380417=b.toNat-x.toNat := by omega_using [hb, h]
    rw [ite_eq_left (by bv_omega),he]
    bv_omega

end VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
