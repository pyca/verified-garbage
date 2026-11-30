module

public import VerifiedGarbage.TCB.RISCV64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.BrainpoolP224r1
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.RISCV64
import VerifiedGarbage.Proof.Ecdh.RISCV64.BrainpoolP224r1.PublicKeyVerified
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ecdh.RISCV64.BrainpoolP224r1.EcdhLit
import VerifiedGarbage.Proof.BrainpoolP224r1.RISCV64.Law
import VerifiedGarbage.Impl.EcKey.Compressed.BrainpoolP224r1.RISCV64
import VerifiedGarbage.Proof.EcKey.Compressed.RISCV64.BrainpoolP224r1.Verified
import VerifiedGarbage.Proof.EcKey.Compressed.RISCV64.BrainpoolP224r1.Lit
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # brainpoolP224r1 public keys (FIPS 186-5 §A.2) on RISC-V -/

namespace VG.Artifacts.EcBrainpoolP224r1.RISCV64

open VG.Proof.BrainpoolP224r1.RISCV64 (hasLaw)

public def artifacts : List (Artifact RISCV64.target) := [
  Spec.EcKey.BrainpoolP224r1.publicKeyApi.artifact RISCV64.target {
    code := Impl.Ecdh.RISCV64.Fn.publicKeyBrainpoolP224r1
    verified := Proof.Ecdh.RISCV64.BrainpoolP224r1.publicKey_scrubbed hasLaw.law },
  Spec.EcKey.BrainpoolP224r1.inst.compressPublicKeyApi.artifact RISCV64.target {
    code := Impl.EcKey.Compressed.RISCV64.Fn.compressBrainpoolP224r1
    verified := Proof.EcKey.Compressed.RISCV64.BrainpoolP224r1.compress_scrubbed },
  Spec.EcKey.BrainpoolP224r1.inst.decompressPublicKeyApi.artifact RISCV64.target {
    code := Impl.EcKey.Compressed.RISCV64.Fn.decompressBrainpoolP224r1
    verified := Proof.EcKey.Compressed.RISCV64.BrainpoolP224r1.decompress_scrubbed hasLaw.law }]

spec_apis artifacts

end VG.Artifacts.EcBrainpoolP224r1.RISCV64
