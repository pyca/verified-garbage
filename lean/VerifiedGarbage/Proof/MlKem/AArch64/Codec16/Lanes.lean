module
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.Spec.MlKem

import VerifiedGarbage.Proof.MlKem.Encode
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Rc4.AArch64.Vec

/-! # Vector coefficient packing and byte selection -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Codec16
open VG VG.AArch64 VG.Proof.MlKem.AArch64

def packed (x y : BitVec 128) : BitVec 128 :=
  VPermOp.eval .uzp1 .s4 x y |||
    VArr.s4.map2 (fun _ _ b => b <<< 12) 0 (VPermOp.eval .uzp2 .s4 x y)

theorem vword_or (x y : BitVec 128) (e : Nat) :
    vword (x ||| y) e = vword x e ||| vword y e := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [vword,hi]

theorem vbyte_word (x : BitVec 128) (j : Nat) :
    vbyte x j = (vword x (j/4)).extractLsb' (8*(j%4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vbyte,vword,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,
    show 8*(j%4)+i < 32 by omega_using [hi]]
  exact congrArg _ (by omega_using [])

def tbl (x mask : BitVec 128) : BitVec 128 := ofVBytes fun i =>
  let j := (vbyte mask i).toNat
  if j < 16 then vbyte x j else 0

end VG.Proof.MlKem.AArch64.Codec16
