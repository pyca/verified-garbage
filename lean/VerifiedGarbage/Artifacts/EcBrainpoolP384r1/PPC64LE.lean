module

public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.BrainpoolP384r1
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
import VerifiedGarbage.Proof.EcKey.PPC64LE.Scrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.BrainpoolP384r1.PPC64LE.Law
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # brainpoolP384r1 public keys (FIPS 186-5 §A.2) on PPC64LE -/

namespace VG.Artifacts.EcBrainpoolP384r1.PPC64LE

open VG.Proof.BrainpoolP384r1.PPC64LE (hasLaw)

public def artifacts : List (Artifact PPC64LE.target) := [
  Spec.EcKey.BrainpoolP384r1.publicKeyApi.artifact PPC64LE.target {
    code := Impl.EcKey.PPC64LE.Fn.brainpoolp384r1PublicKey
    verified := Proof.EcKey.PPC64LE.Scrub.brainpoolp384r1PublicKey_scrubbed hasLaw.law hasLaw.inv },
  Spec.EcKey.BrainpoolP384r1.inst.compressPublicKeyApi.artifact PPC64LE.target {
    code := Impl.EcKey.PPC64LE.Fn.brainpoolp384r1Compress
    verified := Proof.EcKey.PPC64LE.Scrub.brainpoolp384r1Compress_scrubbed },
  Spec.EcKey.BrainpoolP384r1.inst.decompressPublicKeyApi.artifact PPC64LE.target {
    code := Impl.EcKey.PPC64LE.Fn.brainpoolp384r1Decompress
    verified := Proof.EcKey.PPC64LE.Scrub.brainpoolp384r1Decompress_scrubbed hasLaw.law }]

spec_apis artifacts

end VG.Artifacts.EcBrainpoolP384r1.PPC64LE
