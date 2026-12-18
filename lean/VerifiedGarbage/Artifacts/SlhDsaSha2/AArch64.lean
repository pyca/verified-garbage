module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.AArch64.Fn
import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSha2
import VerifiedGarbage.Proof.SlhDsa.AArch64.Shared
import VerifiedGarbage.Proof.SlhDsa.AArch64.PublicKey
import VerifiedGarbage.Proof.Variants.SlhDsaSha2.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on AArch64 -/

namespace VG.Artifacts.SlhDsaSha2.AArch64

open VG
open VG.Proof.SlhDsa.AArch64 (Sha2Impl)

def artifacts128s (V : Sha2Impl) : List (Artifact AArch64.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact AArch64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.AArch64.Fn.keyGenSha2Shared Spec.SlhDsa.sha2_128s (V.fns "128s") V.C.name "128s"
    verified := Proof.SlhDsa.AArch64.Sha2Scrub.keyGen_scrubbed V
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signSha2_128sApi.artifact AArch64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.AArch64.Fn.signSha2Shared Spec.SlhDsa.sha2_128s (V.fns "128s") V.C.name "128s"
    verified := Proof.SlhDsa.AArch64.Sha2Scrub.sign_scrubbed V
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact AArch64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.AArch64.Fn.detSha2Shared Spec.SlhDsa.sha2_128s (V.fns "128s") V.C.name "128s"
    verified := Proof.SlhDsa.AArch64.Sha2Scrub.signDet_scrubbed V
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.verifySha2_128sApi.artifact AArch64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.AArch64.Fn.verifySha2Shared Spec.SlhDsa.sha2_128s (V.fns "128s") (V.vfns "128s") V.C.name "128s"
    verified := Proof.SlhDsa.AArch64.Sha2Scrub.verify_scrubbed V
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ }]

def publicKeys : List (Artifact AArch64.target) := [
  Spec.SlhDsa.publicKeySha2_128sApi.artifact AArch64.target {
    suffix := ""
    code := Impl.SlhDsa.AArch64.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.AArch64.PublicKey.publicKeySha2_128s_scrubbed
    spSafe := Proof.SlhDsa.AArch64.PublicKey.publicKeySha2_128s_spSafe }]

public def artifacts : List (Artifact AArch64.target) :=
  Proof.Variants.SlhDsaSha2.AArch64.variants.flatMap artifacts128s ++ publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.AArch64
