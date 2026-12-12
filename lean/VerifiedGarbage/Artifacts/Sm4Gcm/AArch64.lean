module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Sm4.Gcm.Contract
import VerifiedGarbage.Impl.Sm4Gcm.AArch64.Fn
import VerifiedGarbage.Impl.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.AesGcm.AArch64.GhashImpls
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Variants.Sm4Gcm.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SM4-GCM (NIST SP 800-38D, RFC 8998) on AArch64 -/

-- SM4-GCM (NIST SP 800-38D with SM4, RFC 8998) on AArch64
namespace VG.Artifacts.Sm4Gcm.AArch64.Sm4Gcm

open VG.Proof.Sm4Gcm.AArch64

/-- The artifacts calling the implementations the variant `v` names. -/
def artifactsOf (v : GcmVariant) : List (Artifact AArch64.target) := [
  Spec.Sm4.Gcm.sealApi.artifact AArch64.target {
    suffix := v.impl.suffix
    code := Impl.Sm4Gcm.AArch64.Fn.«seal» v.calls
    verified := Proof.Sm4Gcm.AArch64.seal_scrubbed v },
  Spec.Sm4.Gcm.openApi.artifact AArch64.target {
    suffix := v.impl.suffix
    code := Impl.Sm4Gcm.AArch64.Fn.«open» v.calls v.impl.ctrSuffix
    verified := Proof.Sm4Gcm.AArch64.open_scrubbed v },
  Spec.Sm4.Gcm.streamEncryptApi.artifact AArch64.target {
    suffix := v.impl.suffix
    code := Impl.Sm4Gcm.AArch64.Fn.streamEncrypt v.calls
    verified := Proof.Sm4Gcm.AArch64.streamEncrypt_scrubbed v },
  Spec.Sm4.Gcm.streamDecryptApi.artifact AArch64.target {
    suffix := v.impl.suffix
    code := Impl.Sm4Gcm.AArch64.Fn.streamDecrypt v.calls
    verified := Proof.Sm4Gcm.AArch64.streamDecrypt_scrubbed v },
  Spec.Sm4.Gcm.streamFinishApi.artifact AArch64.target {
    suffix := v.impl.suffix
    code := Impl.Sm4Gcm.AArch64.Fn.streamFinish v.calls
    verified := Proof.Sm4Gcm.AArch64.streamFinish_scrubbed v },
  Spec.Sm4.Gcm.streamVerifyApi.artifact AArch64.target {
    suffix := v.impl.suffix
    code := Impl.Sm4Gcm.AArch64.Fn.streamVerify v.calls
    verified := Proof.Sm4Gcm.AArch64.streamVerify_scrubbed v }]

/-- `vg_sm4_gcm_init`, which calls only the implementation of `vg_sm4_ctr32`. -/
def artifactsInit (v : GcmVariant) : List (Artifact AArch64.target) := [
  Spec.Sm4.Gcm.initApi.artifact AArch64.target {
    suffix := v.impl.ctrSuffix
    code := Impl.Sm4Gcm.AArch64.Fn.init v.calls
    verified := Proof.Sm4Gcm.AArch64.init_scrubbed v }]

/-- The artifacts calling the implementations the variant `v` names: those
that call only the implementation of `vg_sm4_ctr32` with the baseline
implementation of `vg_ghash` (`GcmVariant.ctrOnly`), of which the other
variants would be the same functions. -/
def artifacts (v : GcmVariant) : List (Artifact AArch64.target) :=
  v.ctrOnly.flatMap artifactsInit ++ artifactsOf v

end VG.Artifacts.Sm4Gcm.AArch64.Sm4Gcm

namespace VG.Artifacts.Sm4Gcm.AArch64

public def artifacts : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Sm4Gcm.AArch64.variants.flatMap Sm4Gcm.artifacts

spec_apis artifacts

end VG.Artifacts.Sm4Gcm.AArch64
