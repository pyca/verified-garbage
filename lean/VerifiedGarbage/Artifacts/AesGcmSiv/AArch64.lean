module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.GcmSiv.Contract
import VerifiedGarbage.Impl.AesGcmSiv.AArch64.Fn
import VerifiedGarbage.Proof.AesGcmSiv.AArch64.Stitch.Verified
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Variants.AesGcm.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # AES-GCM-SIV (RFC 8452) on AArch64 -/

namespace VG.Artifacts.AesGcmSiv.AArch64

open VG.Proof.AesGcm.AArch64 (GcmVariant)
open VG.Proof.AesGcmSiv.AArch64

/-- The artifacts of a variant, from the implementations it names. -/
def artifactsD (g : GcmVariant) : List (Artifact AArch64.target) := [
  Spec.GcmSiv.sealApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcmSiv.AArch64.Fn.seal g.calls
    verified := Proof.AesGcmSiv.AArch64.Stitch.seal_scrubbed g },
  Spec.GcmSiv.openApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcmSiv.AArch64.Fn.open g.calls
    verified := Proof.AesGcmSiv.AArch64.Stitch.open_scrubbed g }]

/-- The artifacts of the variant `g`, which call its implementation of `vg_aes_ctr32` by its address. -/
def artifactsS (g : GcmVariant) : List (Artifact AArch64.target) := [
  Spec.GcmSiv.sealApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcmSiv.AArch64.Fn.sealS g.calls
    verified := Proof.AesGcmSiv.AArch64.Stitch.sealS_scrubbed g },
  Spec.GcmSiv.openApi.artifact AArch64.target {
    suffix := g.impl.suffix
    code := Impl.AesGcmSiv.AArch64.Fn.openS g.calls
    verified := Proof.AesGcmSiv.AArch64.Stitch.openS_scrubbed g }]

/-- The artifacts of a variant: those of one with PMULL call its
implementations directly (`GcmVariant.direct`). -/
def artifactsFor (g : GcmVariant) : List (Artifact AArch64.target) :=
  (GcmVariant.direct g).flatMap artifactsD ++ (GcmVariant.viaRegs g).flatMap artifactsS

public def artifacts : List (Artifact AArch64.target) :=
  VG.Proof.Variants.AesGcm.AArch64.variants.flatMap artifactsFor

spec_apis artifacts

end VG.Artifacts.AesGcmSiv.AArch64
