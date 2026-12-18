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

/-! # SLH-DSA (FIPS 205) with SHAKE on PPC64LE -/

namespace VG.Artifacts.SlhDsaShake.PPC64LE

public def artifacts : List (Artifact PPC64LE.target) := [
  Spec.SlhDsa.keyGenShake_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.keyGen Spec.SlhDsa.shake_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128s "128s")
    verified := Proof.SlhDsa.PPC64LE.Scrub.keyGen128s_scrubbed },
  Spec.SlhDsa.signShake_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.sign Spec.SlhDsa.shake_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128s "128s") "128s"
    verified := Proof.SlhDsa.PPC64LE.Scrub.sign128s_scrubbed },
  Spec.SlhDsa.signDeterministicShake_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.signDeterministic Spec.SlhDsa.shake_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128s "128s") "128s"
    verified := Proof.SlhDsa.PPC64LE.Scrub.signDet128s_scrubbed },
  Spec.SlhDsa.verifyShake_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.verify Spec.SlhDsa.shake_128s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128s "128s") (Impl.SlhDsa.PPC64LE.Verify.VFns.ofShake Spec.SlhDsa.shake_128s "128s")
    verified := Proof.SlhDsa.PPC64LE.Scrub.verify128s_scrubbed },
  Spec.SlhDsa.publicKeyShake_128sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.publicKey Spec.SlhDsa.shake_128s
    verified := Proof.SlhDsa.PPC64LE.Scrub.publicKey128s_scrubbed },
  Spec.SlhDsa.keyGenShake_128fApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.keyGen Spec.SlhDsa.shake_128f (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128f "128f")
    verified := Proof.SlhDsa.PPC64LE.Scrub.keyGen128f_scrubbed },
  Spec.SlhDsa.signShake_128fApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.sign Spec.SlhDsa.shake_128f (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128f "128f") "128f"
    verified := Proof.SlhDsa.PPC64LE.Scrub.sign128f_scrubbed },
  Spec.SlhDsa.signDeterministicShake_128fApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.signDeterministic Spec.SlhDsa.shake_128f (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128f "128f") "128f"
    verified := Proof.SlhDsa.PPC64LE.Scrub.signDet128f_scrubbed },
  Spec.SlhDsa.verifyShake_128fApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.verify Spec.SlhDsa.shake_128f (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_128f "128f") (Impl.SlhDsa.PPC64LE.Verify.VFns.ofShake Spec.SlhDsa.shake_128f "128f")
    verified := Proof.SlhDsa.PPC64LE.Scrub.verify128f_scrubbed },
  Spec.SlhDsa.publicKeyShake_128fApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.publicKey Spec.SlhDsa.shake_128f
    verified := Proof.SlhDsa.PPC64LE.Scrub.publicKey128f_scrubbed },
  Spec.SlhDsa.keyGenShake_256sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.keyGen Spec.SlhDsa.shake_256s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_256s "256s")
    verified := Proof.SlhDsa.PPC64LE.Scrub.keyGen256s_scrubbed },
  Spec.SlhDsa.signShake_256sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.sign Spec.SlhDsa.shake_256s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_256s "256s") "256s"
    verified := Proof.SlhDsa.PPC64LE.Scrub.sign256s_scrubbed },
  Spec.SlhDsa.signDeterministicShake_256sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.signDeterministic Spec.SlhDsa.shake_256s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_256s "256s") "256s"
    verified := Proof.SlhDsa.PPC64LE.Scrub.signDet256s_scrubbed },
  Spec.SlhDsa.verifyShake_256sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.verify Spec.SlhDsa.shake_256s (Impl.SlhDsa.PPC64LE.Shake.Fns.ofShake Spec.SlhDsa.shake_256s "256s") (Impl.SlhDsa.PPC64LE.Verify.VFns.ofShake Spec.SlhDsa.shake_256s "256s")
    verified := Proof.SlhDsa.PPC64LE.Scrub.verify256s_scrubbed },
  Spec.SlhDsa.publicKeyShake_256sApi.artifact PPC64LE.target {
    code := Impl.SlhDsa.PPC64LE.Fn.publicKey Spec.SlhDsa.shake_256s
    verified := Proof.SlhDsa.PPC64LE.Scrub.publicKey256s_scrubbed }]

spec_apis artifacts

end VG.Artifacts.SlhDsaShake.PPC64LE
