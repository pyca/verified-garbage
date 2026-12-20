module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ofb.Contract
public import VerifiedGarbage.Spec.Ofb.Final
import VerifiedGarbage.Proof.AesOfb.AArch64.Final
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Variants.AesBlocks.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # AES-OFB (NIST SP 800-38A §6.4) on AArch64 -/

namespace VG.Artifacts.AesOfb.AArch64

open VG.Proof.AesOfb.AArch64

public def artifacts : List (Artifact AArch64.target) :=
  VG.Proof.Variants.AesBlocks.AArch64.variants.flatMap fun (v : Proof.Aes.AArch64.BlocksImpl) => [
    Spec.Ofb.aesApi.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.AesOfb.AArch64.Fn.crypt v.enc
      verified := Proof.AesOfb.AArch64.crypt_scrubbed v },
    Spec.Ofb.aesFinalApi.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.AesOfb.AArch64.Fn.cryptFinal.framed v.enc v.suffix
      verified := Proof.AesOfb.AArch64.cryptFinal_scrubbed.framed v }]

spec_apis artifacts

end VG.Artifacts.AesOfb.AArch64
