module

public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignContractGeometry
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignFnInput
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignPrivateCall
public import VerifiedGarbage.Spec.RsaPkcs1Sig.Contract
import VerifiedGarbage.Proof.Dsa.X86.Layout
import VerifiedGarbage.Proof.Dsa.X86.RandomFinish
import VerifiedGarbage.Proof.Dsa.X86.VerifyingABI
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Rsa.X86.PrivFnTiming
import VerifiedGarbage.Proof.Rsa.X86.PrivReleaseTiming
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignBlocksTiming
import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.SignBodyTiming
import VerifiedGarbage.Spec.Weierstrass

/-! # Extract the shared contract's public cdecl arguments and key bytes -/

@[expose] public section

end

/-! # Stack allocation and saved-register restoration reveal only public addresses -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86.Sgn
open VG VG.X86 VG.Impl.RsaPkcs1Sig.X86.Sign
open VG.Proof.Rsa.X86.PrivChecked (CrtImpl privCode sp_agree)
open VG.Proof.Dsa.X86 (allocated)

theorem allocation_state {n : Nat} {s a : State} (h : isa.push (.alloc n) s = some a) :
    a = allocated n s := by
  simp only [isa, push] at h
  split at h <;> cases h
  rfl

end VG.Proof.RsaPkcs1Sig.X86.Sgn
