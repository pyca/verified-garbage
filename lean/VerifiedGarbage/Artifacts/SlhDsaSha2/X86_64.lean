module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.X86_64.Shared
import VerifiedGarbage.Proof.SlhDsa.X86_64.SharedSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.PublicKey
import VerifiedGarbage.Proof.Variants.SlhDsaSha2.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on x86-64 -/

namespace VG.Artifacts.SlhDsaSha2.X86_64

open VG
open VG.Proof.SlhDsa.X86_64 (Sha2Impl)

def artifacts128s (V : Sha2Impl) : List (Artifact X86_64.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact X86_64.target {
    suffix := V.sfx
    code := Impl.SlhDsa.X86_64.Shared.keyGenSha2 V.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s") "128s" V.sfx
    verified := Proof.SlhDsa.X86_64.Shared.keyGenSha2_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.Shared.keyGenSha2_spSafe V },
  Spec.SlhDsa.signSha2_128sApi.artifact X86_64.target {
    suffix := V.sfx
    code := Impl.SlhDsa.X86_64.Shared.signSha2 V.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s") "128s" V.sfx
    verified := Proof.SlhDsa.X86_64.Shared.signSha2_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.Shared.signSha2_spSafe V },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact X86_64.target {
    suffix := V.sfx
    code := Impl.SlhDsa.X86_64.Shared.signDeterministicSha2 V.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s")
      "128s" V.sfx
    verified := Proof.SlhDsa.X86_64.Shared.signDeterministicSha2_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.Shared.signDeterministicSha2_spSafe V }]

def verify128s (V : Sha2Impl) : List (Artifact X86_64.target) := [
  Spec.SlhDsa.verifySha2_128sApi.artifact X86_64.target {
    suffix := V.sfx
    code := Impl.SlhDsa.X86_64.Shared.verifySha2 V.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s") "128s" V.sfx
    verified := Proof.SlhDsa.X86_64.Shared.verifySha2_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.Shared.verifySha2_spSafe V }]

def publicKeys : List (Artifact X86_64.target) := [
  Spec.SlhDsa.publicKeySha2_128sApi.artifact X86_64.target {
    suffix := ""
    code := Impl.SlhDsa.X86_64.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.X86_64.PublicKey.publicKeySha2_128s_scrubbed
    spSafe := Proof.SlhDsa.X86_64.PublicKey.publicKeySha2_128s_spSafe }]

public def artifacts : List (Artifact X86_64.target) :=
  Proof.Variants.SlhDsaSha2.X86_64.variants.flatMap artifacts128s ++
    Proof.Variants.SlhDsaSha2.X86_64.verifyVariants.flatMap verify128s ++ publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.X86_64
