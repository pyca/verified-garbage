module

public import VerifiedGarbage.Proof.CmacAes.AArch64.ByAddr
public import VerifiedGarbage.Proof.Variants.AesCtr32.AArch64.Neon
import VerifiedGarbage.Proof.Framework.KernelRfl

/-! # The implementations of `CmacAesUpdate` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.CmacAesUpdate.AArch64

open VG.Proof.CmacAes.AArch64 (CtrByAddr)

def aese : Proof.CmacAes.AArch64.UpdateImpl := .aese

theorem neon_self : Impl.Sha3.AArch64.Code.viaDAt (Impl.CmacAes.AArch64.fnsD Proof.Variants.AesCtr32.AArch64.neon.callee)
    Proof.Variants.AesCtr32.AArch64.neon.callee.code = Proof.Variants.AesCtr32.AArch64.neon.callee.code := by
  kernel_rfl

theorem scalar_self : Impl.Sha3.AArch64.Code.viaDAt (Impl.CmacAes.AArch64.fnsD Proof.Aes.AArch64.Ctr32Impl.scalar.callee)
    Proof.Aes.AArch64.Ctr32Impl.scalar.callee.code = Proof.Aes.AArch64.Ctr32Impl.scalar.callee.code := by
  kernel_rfl

/-- Those whose callers have code of their own for each. -/
def direct := [aese]

/-- The implementations of `vg_aes_ctr32` of those whose callers share code
that calls it by its address, after `direct`, best first. -/
def byAddr : List CtrByAddr :=
  [⟨Proof.Variants.AesCtr32.AArch64.neon, rfl, rfl, neon_self⟩, ⟨.scalar, rfl, rfl, scalar_self⟩]

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := direct ++ byAddr.map fun v => .ctr32 v.ctr

end VG.Proof.Variants.CmacAesUpdate.AArch64
