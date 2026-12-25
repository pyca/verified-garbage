module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.BrainpoolP512r1
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
import VerifiedGarbage.Impl.EcKey.BrainpoolP512r1.AArch64
import VerifiedGarbage.Proof.BrainpoolP512r1.AArch64.Law
import VerifiedGarbage.Proof.EcKey.AArch64.BrainpoolP512r1.Verified
import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.BrainpoolP512r1
import VerifiedGarbage.Proof.EcKey.Compressed.AArch64.BrainpoolP512r1Decompress
import VerifiedGarbage.Proof.EcKey.AArch64.BrainpoolP512r1.Lit
import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # brainpoolP512r1 public keys (FIPS 186-5 §A.2) on AArch64 -/

namespace VG.Artifacts.EcBrainpoolP512r1.AArch64

open VG.Proof.BrainpoolP512r1.AArch64 (hasLaw)

public def artifacts : List (Artifact AArch64.target) := [
  Spec.EcKey.BrainpoolP512r1.publicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyBrainpoolP512r1
    verified := Proof.EcKey.AArch64.BrainpoolP512r1.pk_scrubbed hasLaw.law hasLaw.inv },
  Spec.EcKey.BrainpoolP512r1.inst.compressPublicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.compressBrainpoolP512r1
    verified := Proof.EcKey.Compressed.AArch64.BrainpoolP512r1.scrubbed hasLaw.inv },
  Spec.EcKey.BrainpoolP512r1.inst.decompressPublicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.decompressBrainpoolP512r1
    verified := Proof.EcKey.Compressed.AArch64.BrainpoolP512r1Decompress.scrubbed hasLaw.law hasLaw.inv }]

spec_apis artifacts

end VG.Artifacts.EcBrainpoolP512r1.AArch64
