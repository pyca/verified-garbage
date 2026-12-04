module
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductWord
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! ### `MlDsa.AArch64.Optimized.ProductVec`, which only this module used -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64 (VChg wp_ldrq)
open VG.Proof.MlDsa.Arith

theorem ofInt_nat_eq (a : Nat) : ofInt (a : Int) = ofNat a := by
  apply Fin.ext
  change ((a : Int) % (q : Int)).toNat % q = a % q
  rw [← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]

structure ProductConstants (s : State) : Prop where
  qv : s.v .v31 = ofVWords (BitVec.ofNat 32 q) (BitVec.ofNat 32 q)
    (BitVec.ofNat 32 q) (BitVec.ofNat 32 q)
  qiv : s.v .v30 = ofVWords (BitVec.ofNat 32 montQInv) (BitVec.ofNat 32 montQInv)
    (BitVec.ofNat 32 montQInv) (BitVec.ofNat 32 montQInv)

theorem ProductConstants.chg {s t : State} (h : ProductConstants s)
    {rs : List VReg} (k : VChg rs s t) (h30 : VReg.v30 ∉ rs) (h31 : VReg.v31 ∉ rs) :
    ProductConstants t := ⟨by rw [k.get _ h31]; exact h.qv, by rw [k.get _ h30]; exact h.qiv⟩

end VG.Proof.MlDsa.AArch64.Optimized
