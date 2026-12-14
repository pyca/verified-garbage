module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.X86_64.Fn
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifySha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.SignDetSha2
import VerifiedGarbage.Proof.SlhDsa.X86_64.PublicKey
import VerifiedGarbage.Proof.Variants.SlhDsaSha2.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHA2 on x86-64 -/

namespace VG.Artifacts.SlhDsaSha2.X86_64

open VG
open VG.Proof.SlhDsa.X86_64 (Sha2Impl)

def artifacts128s (V : Sha2Impl) : List (Artifact X86_64.target) := [
  Spec.SlhDsa.keyGenSha2_128sApi.artifact X86_64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.X86_64.Fn.keyGenSha2 V.T.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s")
    verified := Proof.SlhDsa.X86_64.KeyGenSha2.keyGen128s_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.KeyGenSha2.keyGen128s_spSafe V },
  Spec.SlhDsa.signSha2_128sApi.artifact X86_64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.X86_64.Fn.signSha2 V.T.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s")
    verified := Proof.SlhDsa.X86_64.SignTop.sign2_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.SignTop.sign2_spSafeFn V },
  Spec.SlhDsa.signDeterministicSha2_128sApi.artifact X86_64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.X86_64.Fn.signDeterministicSha2 V.T.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s")
      "128s" V.T.sfx
    verified := Proof.SlhDsa.X86_64.SignDet.signDetSha2_128s_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.SignDet.signDetSha2_128s_spSafe V },
  Spec.SlhDsa.verifySha2_128sApi.artifact X86_64.target {
    suffix := V.T.sfx
    code := Impl.SlhDsa.X86_64.Fn.verifySha2 V.T.level Spec.SlhDsa.sha2_128s (V.fns Spec.SlhDsa.sha2_128s "128s")
      (Impl.SlhDsa.X86_64.Sha2.vfnsOf "128s" V.T.sfx)
    verified := Proof.SlhDsa.X86_64.VerifyTop.verify2_scrubbed V
    spSafe := Proof.SlhDsa.X86_64.VerifyTop.verify2_spSafeFn V }]

def publicKeys : List (Artifact X86_64.target) := [
  Spec.SlhDsa.publicKeySha2_128sApi.artifact X86_64.target {
    suffix := ""
    code := Impl.SlhDsa.X86_64.Fn.publicKey Spec.SlhDsa.sha2_128s
    verified := Proof.SlhDsa.X86_64.PublicKey.publicKeySha2_128s_scrubbed
    spSafe := Proof.SlhDsa.X86_64.PublicKey.publicKeySha2_128s_spSafe }]

public def artifacts : List (Artifact X86_64.target) :=
  Proof.Variants.SlhDsaSha2.X86_64.variants.flatMap artifacts128s ++ publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaSha2.X86_64
