module

public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.X86.Fn
import VerifiedGarbage.Impl.SlhDsa.X86.FnSha2
import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenSha2
import VerifiedGarbage.Proof.SlhDsa.X86.SignSha2Scrub
import VerifiedGarbage.Proof.SlhDsa.X86.VerifySha2
import VerifiedGarbage.Proof.SlhDsa.X86.PublicKey
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Impls
import VerifiedGarbage.Proof.Variants.Sha256.X86
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on x86 -/

namespace VG.Artifacts.SlhDsaSha2.X86

open VG

def artifacts128s (b : Proof.Sha256.X86.Variants.Backend) : List (Artifact X86.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact X86.target {
    suffix := (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx
    code := Impl.SlhDsa.X86.FnSha2.keyGenSha2 Spec.SlhDsa.sha2_128s
      (Proof.SlhDsa.X86.KeyGenSha2.fnsOf (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s")
    verified := Proof.SlhDsa.X86.KeyGenSha2.keyGenSha2_scrubbed (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b
    spSafe := Proof.SlhDsa.X86.KeyGenSha2.keyGenSha2_spSafe (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b },
  Spec.SlhDsa.signSha2_128sApi.artifact X86.target {
    suffix := (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx
    code := Impl.SlhDsa.X86.FnSha2.signSha2 Spec.SlhDsa.sha2_128s
      (Proof.SlhDsa.X86.SignSha2.fnsOf (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s")
    verified := Proof.SlhDsa.X86.SignSha2.signSha2_scrubbed (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s"
    spSafe := Proof.SlhDsa.X86.SignSha2.signSha2_spSafe (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s" },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact X86.target {
    suffix := (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx
    code := Impl.SlhDsa.X86.FnSha2.signDeterministicSha2 Spec.SlhDsa.sha2_128s
      (Proof.SlhDsa.X86.SignSha2.fnsOf (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s") "128s"
      (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx
    verified := Proof.SlhDsa.X86.SignSha2.signDetSha2_scrubbed (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s"
      (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx
    spSafe := Proof.SlhDsa.X86.SignSha2.signDetSha2_spSafe (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s"
      (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx },
  Spec.SlhDsa.verifySha2_128sApi.artifact X86.target {
    suffix := (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx
    code := Impl.SlhDsa.X86.FnSha2.verifySha2 Spec.SlhDsa.sha2_128s
      (Proof.SlhDsa.X86.KeyGenSha2.fnsOf (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b "128s")
      (Impl.SlhDsa.X86.FnSha2.vfnsOf "128s" (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b).sfx)
    verified := Proof.SlhDsa.X86.VerifySha2.verifySha2_scrubbed (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b
    spSafe := Proof.SlhDsa.X86.VerifySha2.verifySha2_spSafe (Proof.SlhDsa.X86.Thash4Sha2.ofBackend b) b }]

def publicKeys : List (Artifact X86.target) := [
  Spec.SlhDsa.publicKeySha2_128sApi.artifact X86.target {
    code := Impl.SlhDsa.X86.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.X86.PublicKey.publicKeySha2_128s_scrubbed
    spSafe := Proof.SlhDsa.X86.PublicKey.publicKeyFn_spSafe Spec.SlhDsa.sha2_128s }]

public def artifacts : List (Artifact X86.target) :=
  Proof.Variants.Sha256.X86.variants.flatMap artifacts128s ++ publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.X86
