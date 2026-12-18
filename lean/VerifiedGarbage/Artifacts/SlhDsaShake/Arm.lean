module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
import VerifiedGarbage.Proof.SlhDsa.Arm.RegShake
import VerifiedGarbage.Proof.SlhDsa.Arm.PublicKey
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHAKE on ARMv7 -/

namespace VG.Artifacts.SlhDsaShake.Arm

open VG

public def artifacts : List (Artifact Arm.target) := [
  Spec.SlhDsa.keyGenShake_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.keyGen Spec.SlhDsa.shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128s "128s")
    verified := Proof.SlhDsa.Arm.RegShake.keyGen128s },
  Spec.SlhDsa.signShake_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.sign Spec.SlhDsa.shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128s "128s")
    verified := Proof.SlhDsa.Arm.RegShake.sign128s },
  Spec.SlhDsa.signDeterministicShake_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.signDeterministic Spec.SlhDsa.shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128s "128s") "128s"
    verified := Proof.SlhDsa.Arm.RegShake.signDet128s },
  Spec.SlhDsa.verifyShake_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.verify Spec.SlhDsa.shake_128s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128s "128s") (Impl.SlhDsa.Arm.Verify.VFns.ofSet "128s")
    verified := Proof.SlhDsa.Arm.RegShake.verify128s },
  Spec.SlhDsa.publicKeyShake_128sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.publicKey Spec.SlhDsa.shake_128s
    verified := Proof.SlhDsa.Arm.PublicKey.publicKey128s_scrubbed },
  Spec.SlhDsa.keyGenShake_128fApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.keyGen Spec.SlhDsa.shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128f "128f")
    verified := Proof.SlhDsa.Arm.RegShake.keyGen128f },
  Spec.SlhDsa.signShake_128fApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.sign Spec.SlhDsa.shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128f "128f")
    verified := Proof.SlhDsa.Arm.RegShake.sign128f },
  Spec.SlhDsa.signDeterministicShake_128fApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.signDeterministic Spec.SlhDsa.shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128f "128f") "128f"
    verified := Proof.SlhDsa.Arm.RegShake.signDet128f },
  Spec.SlhDsa.verifyShake_128fApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.verify Spec.SlhDsa.shake_128f (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_128f "128f") (Impl.SlhDsa.Arm.Verify.VFns.ofSet "128f")
    verified := Proof.SlhDsa.Arm.RegShake.verify128f },
  Spec.SlhDsa.publicKeyShake_128fApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.publicKey Spec.SlhDsa.shake_128f
    verified := Proof.SlhDsa.Arm.PublicKey.publicKey128f_scrubbed },
  Spec.SlhDsa.keyGenShake_256sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.keyGen Spec.SlhDsa.shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_256s "256s")
    verified := Proof.SlhDsa.Arm.RegShake.keyGen256s },
  Spec.SlhDsa.signShake_256sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.sign Spec.SlhDsa.shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_256s "256s")
    verified := Proof.SlhDsa.Arm.RegShake.sign256s },
  Spec.SlhDsa.signDeterministicShake_256sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.signDeterministic Spec.SlhDsa.shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_256s "256s") "256s"
    verified := Proof.SlhDsa.Arm.RegShake.signDet256s },
  Spec.SlhDsa.verifyShake_256sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.verify Spec.SlhDsa.shake_256s (Impl.SlhDsa.Arm.Shake.Fns.ofSet Spec.SlhDsa.shake_256s "256s") (Impl.SlhDsa.Arm.Verify.VFns.ofSet "256s")
    verified := Proof.SlhDsa.Arm.RegShake.verify256s },
  Spec.SlhDsa.publicKeyShake_256sApi.artifact Arm.target {
    code := Impl.SlhDsa.Arm.Fn.publicKey Spec.SlhDsa.shake_256s
    verified := Proof.SlhDsa.Arm.PublicKey.publicKey256s_scrubbed }]

spec_apis artifacts

end VG.Artifacts.SlhDsaShake.Arm
