module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Sha256.Contract
import VerifiedGarbage.Proof.Sha256.AArch64.Shared
import VerifiedGarbage.Proof.Sha256.AArch64.Sha2.Compress
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Pbkdf2.Md.AArch64.Hashes.Sha256
import VerifiedGarbage.Proof.Pbkdf2.Md.AArch64.Hashes.Sha512
import VerifiedGarbage.Proof.Variants.Sha256Compress.AArch64
import VerifiedGarbage.Proof.Sha256.AArch64.Residue
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SHA-256 (FIPS 180-4) on AArch64 -/

namespace VG.Artifacts.Sha256.AArch64

public def artifacts : List (Artifact AArch64.target) := [
  Spec.Sha256.init224Api.artifact AArch64.target {
    code := Impl.Sha256.AArch64.Stream.init224
    verified := Proof.Sha256.AArch64.Residue.init224_scrubbed },
  Spec.Sha256.initApi.artifact AArch64.target {
    code := Impl.Sha256.AArch64.Stream.init
    verified := Proof.Sha256.AArch64.Residue.init_scrubbed }] ++
  (VG.Proof.Variants.Sha256Compress.AArch64.variants.flatMap fun (v : Proof.Sha256.AArch64.Compress) => [
    Spec.Sha256.finalize224Api.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.Sha256.AArch64.Stream.Fn.finalize224.framed v.name v.code
      verified := Proof.Pbkdf2.Md.AArch64.Sha224.finalize224_scrubbed.framed v },
    Spec.Sha256.digest224Api.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.Sha256.AArch64.Stream.Fn.digest224.framed v.name v.code
      verified := Proof.Pbkdf2.Md.AArch64.Sha224.digest224_scrubbed.framed v }]) ++
  (VG.Proof.Variants.Sha256Compress.AArch64.variants.flatMap fun (v : Proof.Sha256.AArch64.Compress) => [
    Spec.Sha256.updateApi.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.Sha256.AArch64.Stream.Fn.update.framed v.name v.code
      verified := Proof.Pbkdf2.Md.AArch64.Sha256.update_scrubbed.framed v },
    Spec.Sha256.finalizeApi.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.Sha256.AArch64.Stream.Fn.finalize.framed v.name v.code
      verified := Proof.Pbkdf2.Md.AArch64.Sha256.finalize_scrubbed.framed v },
    Spec.Sha256.digest256Api.artifact AArch64.target {
      suffix := v.suffix
      code := Impl.Sha256.AArch64.Stream.Fn.digest256.framed v.name v.code
      verified := Proof.Pbkdf2.Md.AArch64.Sha256.digest256_scrubbed.framed v }])

spec_apis artifacts

end VG.Artifacts.Sha256.AArch64
