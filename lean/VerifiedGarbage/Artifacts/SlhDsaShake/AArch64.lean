module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.AArch64.Fn
import VerifiedGarbage.Proof.SlhDsa.AArch64.Shared
import VerifiedGarbage.Proof.SlhDsa.AArch64.PublicKey
import VerifiedGarbage.Proof.Variants.SlhDsaThash4.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHAKE on AArch64 -/

namespace VG.Artifacts.SlhDsaShake.AArch64

open VG
open VG.Proof.SlhDsa.AArch64
open VG.Proof.SlhDsa.AArch64.KeyGen (fnsOf)
open VG.Proof.SlhDsa.AArch64.VerifyTop (vfnsOf)
open VG.Spec.SlhDsa

-- The all-SHA3 loop is faster on Apple cores, the mixed loop on Neoverse N2.

def artifacts128s (T : Thash4Impl .shake 16) : List (Artifact AArch64.target) := [
  Spec.SlhDsa.keyGenShake_128sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.keyGenShared shake_128s (fnsOf shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.AArch64.Shared.keyGen_ok (p := shake_128s) (.inl rfl) T "128s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signShake_128sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.signShared shake_128s (fnsOf shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.AArch64.Shared.sign_ok (p := shake_128s) (.inl rfl) T "128s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signDeterministicShake_128sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.detShared shake_128s (fnsOf shake_128s T "128s") "128s"
    verified := Proof.SlhDsa.AArch64.Shared.det_ok (p := shake_128s) (.inl rfl) T "128s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.verifyShake_128sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.verifyShared shake_128s (fnsOf shake_128s T "128s") (vfnsOf T "128s") "128s"
    verified := Proof.SlhDsa.AArch64.Shared.verify_ok (p := shake_128s) (.inl rfl) T "128s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ }]

def artifacts128f (T : Thash4Impl .shake 16) : List (Artifact AArch64.target) := [
  Spec.SlhDsa.keyGenShake_128fApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.keyGenShared shake_128f (fnsOf shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.AArch64.Shared.keyGen_ok (p := shake_128f) (.inr (.inl rfl)) T "128f"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signShake_128fApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.signShared shake_128f (fnsOf shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.AArch64.Shared.sign_ok (p := shake_128f) (.inr (.inl rfl)) T "128f"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signDeterministicShake_128fApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.detShared shake_128f (fnsOf shake_128f T "128f") "128f"
    verified := Proof.SlhDsa.AArch64.Shared.det_ok (p := shake_128f) (.inr (.inl rfl)) T "128f"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.verifyShake_128fApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.verifyShared shake_128f (fnsOf shake_128f T "128f") (vfnsOf T "128f") "128f"
    verified := Proof.SlhDsa.AArch64.Shared.verify_ok (p := shake_128f) (.inr (.inl rfl)) T "128f"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ }]

def artifacts16 (T : Thash4Impl .shake 16) : List (Artifact AArch64.target) := artifacts128s T ++ artifacts128f T

def artifacts32 (T : Thash4Impl .shake 32) : List (Artifact AArch64.target) := [
  Spec.SlhDsa.keyGenShake_256sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.keyGenShared shake_256s (fnsOf shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.AArch64.Shared.keyGen_ok (p := shake_256s) (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signShake_256sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.signShared shake_256s (fnsOf shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.AArch64.Shared.sign_ok (p := shake_256s) (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.signDeterministicShake_256sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.detShared shake_256s (fnsOf shake_256s T "256s") "256s"
    verified := Proof.SlhDsa.AArch64.Shared.det_ok (p := shake_256s) (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ },
  Spec.SlhDsa.verifyShake_256sApi.artifact AArch64.target {
    suffix := T.sfx
    vendor := if T.apple then some "apple" else none
    code := Impl.SlhDsa.AArch64.Fn.verifyShared shake_256s (fnsOf shake_256s T "256s") (vfnsOf T "256s") "256s"
    verified := Proof.SlhDsa.AArch64.Shared.verify_ok (p := shake_256s) (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s"
    spSafe := Proof.SlhDsa.AArch64.Shared.spSafe _ }]

def publicKeys : List (Artifact AArch64.target) := [
  Spec.SlhDsa.publicKeyShake_128sApi.artifact AArch64.target {
    suffix := ""
    code := Impl.SlhDsa.AArch64.Fn.publicKey Spec.SlhDsa.shake_128s
    verified := Proof.SlhDsa.AArch64.PublicKey.publicKey128s_scrubbed
    spSafe := Proof.SlhDsa.AArch64.PublicKey.publicKey128s_spSafe },
  Spec.SlhDsa.publicKeyShake_128fApi.artifact AArch64.target {
    suffix := ""
    code := Impl.SlhDsa.AArch64.Fn.publicKey Spec.SlhDsa.shake_128f
    verified := Proof.SlhDsa.AArch64.PublicKey.publicKey128f_scrubbed
    spSafe := Proof.SlhDsa.AArch64.PublicKey.publicKey128f_spSafe },
  Spec.SlhDsa.publicKeyShake_256sApi.artifact AArch64.target {
    suffix := ""
    code := Impl.SlhDsa.AArch64.Fn.publicKey Spec.SlhDsa.shake_256s
    verified := Proof.SlhDsa.AArch64.PublicKey.publicKey256s_scrubbed
    spSafe := Proof.SlhDsa.AArch64.PublicKey.publicKey256s_spSafe }]

public def artifacts : List (Artifact AArch64.target) :=
  Proof.Variants.SlhDsaThash4.AArch64.variants16.flatMap artifacts16 ++
  Proof.Variants.SlhDsaThash4.AArch64.variants32.flatMap artifacts32 ++
  publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaShake.AArch64
