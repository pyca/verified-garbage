module

public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fn
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ScrubKeyGen
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ScrubSign
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ScrubVerify
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on PPC64LE -/

namespace VG.Artifacts.SlhDsaSha2.PPC64LE

public def artifacts : List (Artifact PPC64LE.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.keyGen Spec.SlhDsa.sha2_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1 (Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed) "128s")
    verified := Proof.SlhDsa.PPC64LE.Scrub.keyGenSha2_128s_scrubbed },
  Spec.SlhDsa.signSha2_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.signSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1 (Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed) "128s") "128s"
    verified := Proof.SlhDsa.PPC64LE.Scrub.signSha2_128s_scrubbed },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.signDeterministicSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1 (Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed) "128s") "128s"
    verified := Proof.SlhDsa.PPC64LE.Scrub.signDetSha2_128s_scrubbed },
  Spec.SlhDsa.verifySha2_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.verifySha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.PPC64LE.Thash4Sha2.thash4 Impl.SlhDsa.PPC64LE.Thash4Sha2.thash1 (Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed) "128s") (Impl.SlhDsa.PPC64LE.Verify.VFns.ofSha2 Spec.SlhDsa.sha2_128s "128s")
    verified := Proof.SlhDsa.PPC64LE.Scrub.verifySha2_128s_scrubbed },
  Spec.SlhDsa.publicKeySha2_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.PPC64LE.Scrub.publicKeySha2_128s_scrubbed }]

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.PPC64LE
