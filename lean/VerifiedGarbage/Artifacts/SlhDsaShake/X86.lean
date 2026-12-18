module

public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.SlhDsa.Contract
import VerifiedGarbage.Impl.SlhDsa.X86.Fn
import VerifiedGarbage.Proof.SlhDsa.X86.KeyGenScrub
import VerifiedGarbage.Proof.SlhDsa.X86.PublicKey
import VerifiedGarbage.Proof.SlhDsa.X86.SignScrub
import VerifiedGarbage.Proof.SlhDsa.X86.SignDet
import VerifiedGarbage.Proof.SlhDsa.X86.VerifyTopScrub
import VerifiedGarbage.Proof.Variants.SlhDsaThash4.X86
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # SLH-DSA (FIPS 205) with SHAKE on x86 -/

namespace VG.Artifacts.SlhDsaShake.X86

open VG
open VG.Proof.SlhDsa.X86 (Thash4Impl)

def artifacts16 (T : Thash4Impl .shake 16) : List (Artifact X86.target) := [
  Spec.SlhDsa.keyGenShake_128sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.keyGen Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128s T "128s")
    verified := Proof.SlhDsa.X86.KeyGen.keyGen128s_scrubbed T
    spSafe := Proof.SlhDsa.X86.KeyGen.keyGen128s_spSafe T },
  Spec.SlhDsa.signShake_128sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.sign Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128s T "128s")
    verified := Proof.SlhDsa.X86.Sign.sign128s_scrubbed T
    spSafe := Proof.SlhDsa.X86.Sign.sign128s_spSafe T },
  Spec.SlhDsa.signDeterministicShake_128sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.signDeterministic Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128s T "128s") "128s" T.sfx
    verified := Proof.SlhDsa.X86.SignDet.signDet128s_scrubbed T
    spSafe := Proof.SlhDsa.X86.SignDet.signDet128s_spSafe T },
  Spec.SlhDsa.verifyShake_128sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.verify Spec.SlhDsa.shake_128s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128s T "128s")
      (Proof.SlhDsa.X86.VerifyTop.vfnsOf T "128s")
    verified := Proof.SlhDsa.X86.VerifyTop.verify128s_scrubbed T
    spSafe := Proof.SlhDsa.X86.VerifyTop.verify128s_spSafe T },
  Spec.SlhDsa.keyGenShake_128fApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.keyGen Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128f T "128f")
    verified := Proof.SlhDsa.X86.KeyGen.keyGen128f_scrubbed T
    spSafe := Proof.SlhDsa.X86.KeyGen.keyGen128f_spSafe T },
  Spec.SlhDsa.signShake_128fApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.sign Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128f T "128f")
    verified := Proof.SlhDsa.X86.Sign.sign128f_scrubbed T
    spSafe := Proof.SlhDsa.X86.Sign.sign128f_spSafe T },
  Spec.SlhDsa.signDeterministicShake_128fApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.signDeterministic Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128f T "128f") "128f" T.sfx
    verified := Proof.SlhDsa.X86.SignDet.signDet128f_scrubbed T
    spSafe := Proof.SlhDsa.X86.SignDet.signDet128f_spSafe T },
  Spec.SlhDsa.verifyShake_128fApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.verify Spec.SlhDsa.shake_128f (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_128f T "128f")
      (Proof.SlhDsa.X86.VerifyTop.vfnsOf T "128f")
    verified := Proof.SlhDsa.X86.VerifyTop.verify128f_scrubbed T
    spSafe := Proof.SlhDsa.X86.VerifyTop.verify128f_spSafe T }]

def artifacts32 (T : Thash4Impl .shake 32) : List (Artifact X86.target) := [
  Spec.SlhDsa.keyGenShake_256sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.keyGen Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_256s T "256s")
    verified := Proof.SlhDsa.X86.KeyGen.keyGen256s_scrubbed T
    spSafe := Proof.SlhDsa.X86.KeyGen.keyGen256s_spSafe T },
  Spec.SlhDsa.signShake_256sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.sign Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_256s T "256s")
    verified := Proof.SlhDsa.X86.Sign.sign256s_scrubbed T
    spSafe := Proof.SlhDsa.X86.Sign.sign256s_spSafe T },
  Spec.SlhDsa.signDeterministicShake_256sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.signDeterministic Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_256s T "256s") "256s" T.sfx
    verified := Proof.SlhDsa.X86.SignDet.signDet256s_scrubbed T
    spSafe := Proof.SlhDsa.X86.SignDet.signDet256s_spSafe T },
  Spec.SlhDsa.verifyShake_256sApi.artifact X86.target {
    suffix := T.sfx
    code := Impl.SlhDsa.X86.Fn.verify Spec.SlhDsa.shake_256s (Proof.SlhDsa.X86.Inst.fnsOf Spec.SlhDsa.shake_256s T "256s")
      (Proof.SlhDsa.X86.VerifyTop.vfnsOf T "256s")
    verified := Proof.SlhDsa.X86.VerifyTop.verify256s_scrubbed T
    spSafe := Proof.SlhDsa.X86.VerifyTop.verify256s_spSafe T }]

def publicKeys : List (Artifact X86.target) := [
  Spec.SlhDsa.publicKeyShake_128sApi.artifact X86.target {
    code := Impl.SlhDsa.X86.Fn.publicKey Spec.SlhDsa.shake_128s
    verified := Proof.SlhDsa.X86.PublicKey.publicKey128s_scrubbed
    spSafe := Proof.SlhDsa.X86.PublicKey.publicKeyFn_spSafe Spec.SlhDsa.shake_128s },
  Spec.SlhDsa.publicKeyShake_128fApi.artifact X86.target {
    code := Impl.SlhDsa.X86.Fn.publicKey Spec.SlhDsa.shake_128f
    verified := Proof.SlhDsa.X86.PublicKey.publicKey128f_scrubbed
    spSafe := Proof.SlhDsa.X86.PublicKey.publicKeyFn_spSafe Spec.SlhDsa.shake_128f },
  Spec.SlhDsa.publicKeyShake_256sApi.artifact X86.target {
    code := Impl.SlhDsa.X86.Fn.publicKey Spec.SlhDsa.shake_256s
    verified := Proof.SlhDsa.X86.PublicKey.publicKey256s_scrubbed
    spSafe := Proof.SlhDsa.X86.PublicKey.publicKeyFn_spSafe Spec.SlhDsa.shake_256s }]

public def artifacts : List (Artifact X86.target) :=
  Proof.Variants.SlhDsaThash4.X86.variants16.flatMap artifacts16 ++
  Proof.Variants.SlhDsaThash4.X86.variants32.flatMap artifacts32 ++
  publicKeys

spec_apis artifacts

end VG.Artifacts.SlhDsaShake.X86
