module

public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
import VerifiedGarbage.Proof.SlhDsa.RISCV64.KeyGen
import VerifiedGarbage.Proof.SlhDsa.RISCV64.ScrubSign
import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignDet
import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignSha2
import VerifiedGarbage.Proof.SlhDsa.RISCV64.ScrubVerify
import VerifiedGarbage.Proof.SlhDsa.RISCV64.PublicKey
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on RISC-V -/

namespace VG.Artifacts.SlhDsaSha2.RISCV64

public def artifacts : List (Artifact RISCV64.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.keyGenSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.RISCV64.Fn.sha2Fns Spec.SlhDsa.sha2_128s "128s")
    verified := Proof.SlhDsa.RISCV64.KeyGen.keyGenSha2_128s_scrubbed },
  Spec.SlhDsa.signSha2_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.signSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.RISCV64.Fn.sha2Fns Spec.SlhDsa.sha2_128s "128s")
    verified := Proof.SlhDsa.RISCV64.Sign.signSha2_128s_scrubbed },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.signDeterministicSha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.RISCV64.Fn.sha2Fns Spec.SlhDsa.sha2_128s "128s") "128s"
    verified := Proof.SlhDsa.RISCV64.SignDet.signDetSha2_128s_scrubbed },
  Spec.SlhDsa.verifySha2_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.verifySha2 Spec.SlhDsa.sha2_128s (Impl.SlhDsa.RISCV64.Fn.sha2Fns Spec.SlhDsa.sha2_128s "128s") (Impl.SlhDsa.RISCV64.Verify.VFns.ofSha2 "128s")
    verified := Proof.SlhDsa.RISCV64.VerifyTop.verifySha2_128s_scrubbed },
  Spec.SlhDsa.publicKeySha2_128sApi.artifact RISCV64.target {
    code := Impl.SlhDsa.RISCV64.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.RISCV64.PublicKey.publicKeySha2_128s_scrubbed }]

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.RISCV64
