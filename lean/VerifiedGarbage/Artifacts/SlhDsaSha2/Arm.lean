module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
import VerifiedGarbage.Proof.SlhDsa.Arm.RegSha2
import VerifiedGarbage.Proof.SlhDsa.Arm.PublicKey
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on ARMv7 -/

namespace VG.Artifacts.SlhDsaSha2.Arm

open VG

public def artifacts : List (Artifact Arm.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.keyGenSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s")
    verified := Proof.SlhDsa.Arm.RegSha2.keyGen128s },
  Spec.SlhDsa.signSha2_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.signSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s")
    verified := Proof.SlhDsa.Arm.RegSha2.sign128s },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.signDeterministicSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s") "128s"
    verified := Proof.SlhDsa.Arm.RegSha2.signDet128s },
  Spec.SlhDsa.verifySha2_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.verifySha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSha2 Spec.SlhDsa.sha2_128s Impl.SlhDsa.Arm.Thash4Sha2.thash4 "128s") (Impl.SlhDsa.Arm.Sha2.vfnsOf "128s")
    verified := Proof.SlhDsa.Arm.RegSha2.verify128s },
  Spec.SlhDsa.publicKeySha2_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.Arm.PublicKey.publicKeySha2_128s_scrubbed }]

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.Arm
