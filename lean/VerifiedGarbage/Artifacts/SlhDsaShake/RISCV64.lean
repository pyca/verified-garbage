module

public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
import VerifiedGarbage.Proof.SlhDsa.RISCV64.KeyGen
import VerifiedGarbage.Proof.SlhDsa.RISCV64.ScrubSign
import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignDet
import VerifiedGarbage.Proof.SlhDsa.RISCV64.ScrubVerify
import VerifiedGarbage.Proof.SlhDsa.RISCV64.PublicKey
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHAKE on RISC-V -/

namespace VG.Artifacts.SlhDsaShake.RISCV64

public def artifacts : List (Artifact RISCV64.target) := [
  Spec.SlhDsa.keyGenShake_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.keyGen Spec.SlhDsa.shake_128s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128s "128s")
    verified := Proof.SlhDsa.RISCV64.KeyGen.keyGen128s_scrubbed },
  Spec.SlhDsa.signShake_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.sign Spec.SlhDsa.shake_128s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128s "128s")
    verified := Proof.SlhDsa.RISCV64.Sign.sign128s_scrubbed },
  Spec.SlhDsa.signDeterministicShake_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.signDeterministic Spec.SlhDsa.shake_128s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128s "128s") "128s"
    verified := Proof.SlhDsa.RISCV64.SignDet.signDet128s_scrubbed },
  Spec.SlhDsa.verifyShake_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.verify Spec.SlhDsa.shake_128s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128s "128s") (Impl.SlhDsa.RISCV64.Verify.VFns.ofShake "128s")
    verified := Proof.SlhDsa.RISCV64.VerifyTop.verify128s_scrubbed },
  Spec.SlhDsa.publicKeyShake_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.publicKey Spec.SlhDsa.shake_128s
    verified := Proof.SlhDsa.RISCV64.PublicKey.publicKey128s_scrubbed },
  Spec.SlhDsa.keyGenShake_128fApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.keyGen Spec.SlhDsa.shake_128f (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128f "128f")
    verified := Proof.SlhDsa.RISCV64.KeyGen.keyGen128f_scrubbed },
  Spec.SlhDsa.signShake_128fApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.sign Spec.SlhDsa.shake_128f (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128f "128f")
    verified := Proof.SlhDsa.RISCV64.Sign.sign128f_scrubbed },
  Spec.SlhDsa.signDeterministicShake_128fApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.signDeterministic Spec.SlhDsa.shake_128f (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128f "128f") "128f"
    verified := Proof.SlhDsa.RISCV64.SignDet.signDet128f_scrubbed },
  Spec.SlhDsa.verifyShake_128fApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.verify Spec.SlhDsa.shake_128f (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_128f "128f") (Impl.SlhDsa.RISCV64.Verify.VFns.ofShake "128f")
    verified := Proof.SlhDsa.RISCV64.VerifyTop.verify128f_scrubbed },
  Spec.SlhDsa.publicKeyShake_128fApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.publicKey Spec.SlhDsa.shake_128f
    verified := Proof.SlhDsa.RISCV64.PublicKey.publicKey128f_scrubbed },
  Spec.SlhDsa.keyGenShake_256sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.keyGen Spec.SlhDsa.shake_256s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_256s "256s")
    verified := Proof.SlhDsa.RISCV64.KeyGen.keyGen256s_scrubbed },
  Spec.SlhDsa.signShake_256sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.sign Spec.SlhDsa.shake_256s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_256s "256s")
    verified := Proof.SlhDsa.RISCV64.Sign.sign256s_scrubbed },
  Spec.SlhDsa.signDeterministicShake_256sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.signDeterministic Spec.SlhDsa.shake_256s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_256s "256s") "256s"
    verified := Proof.SlhDsa.RISCV64.SignDet.signDet256s_scrubbed },
  Spec.SlhDsa.verifyShake_256sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.verify Spec.SlhDsa.shake_256s (Impl.SlhDsa.RISCV64.Fn.shakeFns Spec.SlhDsa.shake_256s "256s") (Impl.SlhDsa.RISCV64.Verify.VFns.ofShake "256s")
    verified := Proof.SlhDsa.RISCV64.VerifyTop.verify256s_scrubbed },
  Spec.SlhDsa.publicKeyShake_256sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.publicKey Spec.SlhDsa.shake_256s
    verified := Proof.SlhDsa.RISCV64.PublicKey.publicKey256s_scrubbed }]

spec_apis artifacts

end VG.Artifacts.SlhDsaShake.RISCV64
