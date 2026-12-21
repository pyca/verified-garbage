module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Frame.AArch64.Frames
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.MlDsa.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Variants.Keccak.AArch64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-DSA (FIPS 204) on AArch64 -/

-- ML-DSA (FIPS 204) key generation on AArch64
namespace VG.Artifacts.MlDsa.AArch64.KeyGen

/-- Key generation over the permutation `v`: hoisted matrix seeds, grouped
secret sampling with the four-way samplers of `v`, and positive transform
arithmetic, which needs no CPU feature. Where the paired-state kernels may
use the SHA3 instructions (`pairedSha3`), the matrix entries left after the
groups of four are sampled as a pair; otherwise one at a time. -/
def artifacts (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.keyGen44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.keyGen v.callee Spec.MlDsa.mlDsa44 frames
      verified := Proof.MlDsa.AArch64.Fn.keyGen44 v frames },
    Spec.MlDsa.keyGen65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.keyGen v.callee Spec.MlDsa.mlDsa65 frames
      verified := Proof.MlDsa.AArch64.Fn.keyGen65 v frames },
    Spec.MlDsa.keyGen87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.keyGen v.callee Spec.MlDsa.mlDsa87 frames
      verified := Proof.MlDsa.AArch64.Fn.keyGen87 v frames }]

end VG.Artifacts.MlDsa.AArch64.KeyGen

-- ML-DSA (FIPS 204) public-key hash `tr = H(pk, 64)` on AArch64
namespace VG.Artifacts.MlDsa.AArch64.PkTr

def artifactsFor (frames : Impl.Frame.AArch64.Frames) (v : Proof.Sha3.AArch64.Permutation) : List (Artifact AArch64.target) := [
  Spec.MlDsa.pkTr44Api.artifact AArch64.target {
    suffix := v.callee.suffix
    vendor := v.vendor
    code := Impl.MlDsa.AArch64.Fn.pkTr v.callee Spec.MlDsa.mlDsa44 frames
    verified := Proof.MlDsa.AArch64.Fn.pkTr44 v frames },
  Spec.MlDsa.pkTr65Api.artifact AArch64.target {
    suffix := v.callee.suffix
    vendor := v.vendor
    code := Impl.MlDsa.AArch64.Fn.pkTr v.callee Spec.MlDsa.mlDsa65 frames
    verified := Proof.MlDsa.AArch64.Fn.pkTr65 v frames },
  Spec.MlDsa.pkTr87Api.artifact AArch64.target {
    suffix := v.callee.suffix
    vendor := v.vendor
    code := Impl.MlDsa.AArch64.Fn.pkTr v.callee Spec.MlDsa.mlDsa87 frames
    verified := Proof.MlDsa.AArch64.Fn.pkTr87 v frames }]

def artifacts (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.variants.flatMap (artifactsFor frames)

end VG.Artifacts.MlDsa.AArch64.PkTr

-- ML-DSA (FIPS 204) signing on AArch64
namespace VG.Artifacts.MlDsa.AArch64.Sign
open VG VG.Spec.MlDsa

/-- Signing a message representative, with the key's bytes and with a prepared
key, for each parameter set. -/
def artifacts (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    sign44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa44 "mldsa44" false frames
      verified := Proof.MlDsa.AArch64.Fn.sign44 v false frames },
    preparedSign44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa44 "mldsa44" true frames
      verified := Proof.MlDsa.AArch64.Fn.sign44 v true frames },
    sign65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa65 "mldsa65" false frames
      verified := Proof.MlDsa.AArch64.Fn.sign65 v false frames },
    preparedSign65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa65 "mldsa65" true frames
      verified := Proof.MlDsa.AArch64.Fn.sign65 v true frames },
    sign87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa87 "mldsa87" false frames
      verified := Proof.MlDsa.AArch64.Fn.sign87 v false frames },
    preparedSign87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee mlDsa87 "mldsa87" true frames
      verified := Proof.MlDsa.AArch64.Fn.sign87 v true frames }]

end VG.Artifacts.MlDsa.AArch64.Sign

-- ML-DSA (FIPS 204) on AArch64: signing messages
namespace VG.Artifacts.MlDsa.AArch64.SignMessage
open VG VG.Spec.MlDsa

/-- Signing a message, with the key's bytes and with a prepared key, for each
parameter set. -/
def artifacts (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    signMessage44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa44 "mldsa44" false frames
      verified := Proof.MlDsa.AArch64.Fn.signMessage44 v false frames },
    preparedSignMessage44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa44 "mldsa44" true frames
      verified := Proof.MlDsa.AArch64.Fn.signMessage44 v true frames },
    signMessage65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa65 "mldsa65" false frames
      verified := Proof.MlDsa.AArch64.Fn.signMessage65 v false frames },
    preparedSignMessage65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa65 "mldsa65" true frames
      verified := Proof.MlDsa.AArch64.Fn.signMessage65 v true frames },
    signMessage87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa87 "mldsa87" false frames
      verified := Proof.MlDsa.AArch64.Fn.signMessage87 v false frames },
    preparedSignMessage87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee mlDsa87 "mldsa87" true frames
      verified := Proof.MlDsa.AArch64.Fn.signMessage87 v true frames }]

end VG.Artifacts.MlDsa.AArch64.SignMessage

-- ML-DSA (FIPS 204) on AArch64: signing messages deterministically
namespace VG.Artifacts.MlDsa.AArch64.SignMessageDeterministic
open VG VG.Spec.MlDsa

/-- Signing a message deterministically, with the key's bytes and with a
prepared key, for each parameter set. -/
def artifacts : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    signMessageDeterministic44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa44 "mldsa44" false
      verified := Proof.MlDsa.AArch64.Fn.signMessageDet44 v false },
    preparedSignMessageDeterministic44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa44 "mldsa44" true
      verified := Proof.MlDsa.AArch64.Fn.signMessageDet44 v true },
    signMessageDeterministic65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa65 "mldsa65" false
      verified := Proof.MlDsa.AArch64.Fn.signMessageDet65 v false },
    preparedSignMessageDeterministic65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa65 "mldsa65" true
      verified := Proof.MlDsa.AArch64.Fn.signMessageDet65 v true },
    signMessageDeterministic87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa87 "mldsa87" false
      verified := Proof.MlDsa.AArch64.Fn.signMessageDet87 v false },
    preparedSignMessageDeterministic87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Deterministic.signMessage v.callee mlDsa87 "mldsa87" true
      verified := Proof.MlDsa.AArch64.Fn.signMessageDet87 v true }]

end VG.Artifacts.MlDsa.AArch64.SignMessageDeterministic

-- ML-DSA (FIPS 204) verification on AArch64
namespace VG.Artifacts.MlDsa.AArch64.Verify
open VG VG.Spec.MlDsa

/-- Verifying a signature of a message representative, with the key's bytes and
with a prepared key, for each parameter set. -/
def artifacts (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    verify44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa44 "mldsa44" false frames
      verified := Proof.MlDsa.AArch64.Fn.verify44 v false frames },
    preparedVerify44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa44 "mldsa44" true frames
      verified := Proof.MlDsa.AArch64.Fn.verify44 v true frames },
    verify65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa65 "mldsa65" false frames
      verified := Proof.MlDsa.AArch64.Fn.verify65 v false frames },
    preparedVerify65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa65 "mldsa65" true frames
      verified := Proof.MlDsa.AArch64.Fn.verify65 v true frames },
    verify87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa87 "mldsa87" false frames
      verified := Proof.MlDsa.AArch64.Fn.verify87 v false frames },
    preparedVerify87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee mlDsa87 "mldsa87" true frames
      verified := Proof.MlDsa.AArch64.Fn.verify87 v true frames }]

end VG.Artifacts.MlDsa.AArch64.Verify

-- ML-DSA (FIPS 204) on AArch64: verifying messages
namespace VG.Artifacts.MlDsa.AArch64.VerifyMessageCached
open VG VG.Spec.MlDsa

/-- Verifying a signature of a message, with the key's bytes and with a prepared
key, for each parameter set. -/
def artifacts (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  VG.Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    verifyMessageCached44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa44 "mldsa44" false frames
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage44 v false frames },
    preparedVerifyMessage44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa44 "mldsa44" true frames
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage44 v true frames },
    verifyMessageCached65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa65 "mldsa65" false frames
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage65 v false frames },
    preparedVerifyMessage65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa65 "mldsa65" true frames
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage65 v true frames },
    verifyMessageCached87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa87 "mldsa87" false frames
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage87 v false frames },
    preparedVerifyMessage87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee mlDsa87 "mldsa87" true frames
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage87 v true frames }]

end VG.Artifacts.MlDsa.AArch64.VerifyMessageCached

namespace VG.Artifacts.MlDsa.AArch64

public def artifactsFor (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  KeyGen.artifacts frames ++
  PkTr.artifacts frames ++
  [
    Spec.MlDsa.preparePublicKey44Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.preparePublic Spec.MlDsa.mlDsa44 frames
      verified := Proof.MlDsa.AArch64.Fn.preparePublic44 frames },
    Spec.MlDsa.prepareSecretKey44Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.prepareSecret Spec.MlDsa.mlDsa44 frames
      verified := Proof.MlDsa.AArch64.Fn.prepareSecret44 frames },
    Spec.MlDsa.preparePublicKey65Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.preparePublic Spec.MlDsa.mlDsa65 frames
      verified := Proof.MlDsa.AArch64.Fn.preparePublic65 frames },
    Spec.MlDsa.prepareSecretKey65Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.prepareSecret Spec.MlDsa.mlDsa65 frames
      verified := Proof.MlDsa.AArch64.Fn.prepareSecret65 frames },
    Spec.MlDsa.preparePublicKey87Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.preparePublic Spec.MlDsa.mlDsa87 frames
      verified := Proof.MlDsa.AArch64.Fn.preparePublic87 frames },
    Spec.MlDsa.prepareSecretKey87Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.prepareSecret Spec.MlDsa.mlDsa87 frames
      verified := Proof.MlDsa.AArch64.Fn.prepareSecret87 frames }] ++
  Sign.artifacts frames ++
  SignMessage.artifacts frames ++
  SignMessageDeterministic.artifacts ++
  Verify.artifacts frames ++
  VerifyMessageCached.artifacts frames

spec_apis artifactsFor

/-- The functions in Rust's frames. -/
public def artifacts : List (Artifact AArch64.target) := artifactsFor .rust

spec_apis artifacts

end VG.Artifacts.MlDsa.AArch64
