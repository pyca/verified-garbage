module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackInit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.HighPackMath
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.HighPack
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.HighPack
open VG.Impl.MlDsa.AArch64.Round
open VG.Proof.MlDsa.Round
open VG.Proof.MlDsa.AArch64.Round
open VG.Proof.MlKem.AArch64 (VChg wp_ldrq)

structure HighConstants (g : Nat) (s : State) : Prop where
  add : ∀ e<4, vword (s.v .v17) e=BitVec.ofNat 32 127
  mul : ∀ e<4, vword (s.v .v18) e=BitVec.ofNat 32 (hbMul g)
  round : ∀ e<4, vword (s.v .v19) e=BitVec.ofNat 32 (hbAdd g)
  modulus : ∀ e<4, vword (s.v .v20) e=BitVec.ofNat 32 (dMod g)

theorem HighConstants.chg {g : Nat} {s t : State} (h : HighConstants g s)
    {rs : List VReg} (k : VChg rs s t)
    (h17 : VReg.v17∉rs) (h18 : VReg.v18∉rs) (h19 : VReg.v19∉rs) (h20 : VReg.v20∉rs) :
    HighConstants g t :=
  ⟨by rw [k.get _ h17]; exact h.add,by rw [k.get _ h18]; exact h.mul,
   by rw [k.get _ h19]; exact h.round,by rw [k.get _ h20]; exact h.modulus⟩

end VG.Proof.MlDsa.AArch64.Optimized.HighPack
