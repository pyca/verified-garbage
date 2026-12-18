module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.X86_64.Shared
import VerifiedGarbage.Proof.SlhDsa.X86_64.Shared
import VerifiedGarbage.Proof.SlhDsa.X86_64.SharedSign
import VerifiedGarbage.Proof.SlhDsa.X86_64.SharedVerify
import VerifiedGarbage.Proof.SlhDsa.X86_64.PublicKey
import VerifiedGarbage.Proof.Variants.SlhDsaThash4.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHAKE on x86-64 -/

namespace VG.Artifacts.SlhDsaShake.X86_64

open VG
open VG.Proof.SlhDsa.X86_64 (Thash4Impl)

def artifacts16 (T : Thash4Impl .shake 16) : List (Artifact X86_64.target) := [
  Spec.SlhDsa.keyGenShake_128sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.keyGen T.level Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.X86_64.Shared.keyGen128s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.keyGen_spSafe (.inl rfl) T "128s" },
  Spec.SlhDsa.signShake_128sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.sign T.level Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.X86_64.Shared.sign128s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.sign_spSafe (.inl rfl) T "128s" },
  Spec.SlhDsa.signDeterministicShake_128sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.signDeterministic T.level Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.X86_64.Shared.signDeterministic128s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.signDeterministic_spSafe (.inl rfl) T "128s" },
  Spec.SlhDsa.verifyShake_128sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.verify T.level Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.X86_64.Shared.verify128s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.verify_spSafe (.inl rfl) T "128s" },
  Spec.SlhDsa.keyGenShake_128fApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.keyGen T.level Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.X86_64.Shared.keyGen128f_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.keyGen_spSafe (.inr (.inl rfl)) T "128f" },
  Spec.SlhDsa.signShake_128fApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.sign T.level Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.X86_64.Shared.sign128f_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.sign_spSafe (.inr (.inl rfl)) T "128f" },
  Spec.SlhDsa.signDeterministicShake_128fApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.signDeterministic T.level Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.X86_64.Shared.signDeterministic128f_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.signDeterministic_spSafe (.inr (.inl rfl)) T "128f" },
  Spec.SlhDsa.verifyShake_128fApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.verify T.level Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.X86_64.Shared.verify128f_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.verify_spSafe (.inr (.inl rfl)) T "128f" }]

def artifacts32 (T : Thash4Impl .shake 32) : List (Artifact X86_64.target) := [
  Spec.SlhDsa.keyGenShake_256sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.keyGen T.level Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.X86_64.Shared.keyGen256s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.keyGen_spSafe (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s" },
  Spec.SlhDsa.signShake_256sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.sign T.level Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.X86_64.Shared.sign256s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.sign_spSafe (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s" },
  Spec.SlhDsa.signDeterministicShake_256sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.signDeterministic T.level Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.X86_64.Shared.signDeterministic256s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.signDeterministic_spSafe (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s" },
  Spec.SlhDsa.verifyShake_256sApi.artifact X86_64.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86_64.Shared.verify T.level Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86_64.Shared.fnsOf Spec.SlhDsa.shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.X86_64.Shared.verify256s_scrubbed T
    spSafe := Proof.SlhDsa.X86_64.Shared.verify_spSafe (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s" }]

def publicKeys : List (Artifact X86_64.target) := [
  Spec.SlhDsa.publicKeyShake_128sApi.artifact X86_64.target {
    suffix := ""
    code := Impl.SlhDsa.X86_64.Fn.publicKey Spec.SlhDsa.shake_128s
    verified := Proof.SlhDsa.X86_64.PublicKey.publicKey128s_scrubbed
    spSafe := Proof.SlhDsa.X86_64.PublicKey.publicKey128s_spSafe },
  Spec.SlhDsa.publicKeyShake_128fApi.artifact X86_64.target {
    suffix := ""
    code := Impl.SlhDsa.X86_64.Fn.publicKey Spec.SlhDsa.shake_128f
    verified := Proof.SlhDsa.X86_64.PublicKey.publicKey128f_scrubbed
    spSafe := Proof.SlhDsa.X86_64.PublicKey.publicKey128f_spSafe },
  Spec.SlhDsa.publicKeyShake_256sApi.artifact X86_64.target {
    suffix := ""
    code := Impl.SlhDsa.X86_64.Fn.publicKey Spec.SlhDsa.shake_256s
    verified := Proof.SlhDsa.X86_64.PublicKey.publicKey256s_scrubbed
    spSafe := Proof.SlhDsa.X86_64.PublicKey.publicKey256s_spSafe }]

public def artifacts : List (Artifact X86_64.target) :=
  Proof.Variants.SlhDsaThash4.X86_64.variants16.flatMap artifacts16 ++
  Proof.Variants.SlhDsaThash4.X86_64.variants32.flatMap artifacts32 ++
  publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaShake.X86_64
