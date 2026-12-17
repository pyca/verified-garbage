module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Impl.MlDsa.X86_64.Fn
import VerifiedGarbage.Impl.MlDsa.X86_64.Deterministic
import VerifiedGarbage.Proof.MlDsa.X86_64.DetScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.FnScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.SignScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.VerifyScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Scrub
import VerifiedGarbage.Proof.Variants.MlDsaArith.X86_64
import VerifiedGarbage.Proof.Variants.Keccak.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-DSA (FIPS 204) on x86-64 -/

-- ML-DSA (FIPS 204) on x86-64: key generation
namespace VG.Artifacts.MlDsa.X86_64.KeyGen

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.keyGen44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa44_keygen_shared" (v.level.join k.callee.vec) v.code k.callee Spec.MlDsa.mlDsa44
    verified := Proof.MlDsa.X86_64.FnScrub.keyGen44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.FnScrub.keyGen44_spSafe v k },
  Spec.MlDsa.keyGen65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa65_keygen_shared" (v.level.join k.callee.vec) v.code k.callee Spec.MlDsa.mlDsa65
    verified := Proof.MlDsa.X86_64.FnScrub.keyGen65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.FnScrub.keyGen65_spSafe v k },
  Spec.MlDsa.keyGen87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa87_keygen_shared" (v.level.join k.callee.vec) v.code k.callee Spec.MlDsa.mlDsa87
    verified := Proof.MlDsa.X86_64.FnScrub.keyGen87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.FnScrub.keyGen87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.KeyGen

-- ML-DSA (FIPS 204) on x86-64: preparing keys
namespace VG.Artifacts.MlDsa.X86_64.PreparedKey

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : Proof.MlDsa.X86_64.PreparedKey.Scrub.PrepImpl) :
    List (Artifact X86_64.target) := [
  Spec.MlDsa.preparePublicKey44Api.artifact X86_64.target {
    suffix := v.arith.code.sfx
    code := Impl.MlDsa.X86_64.Fn.preparePublic v.arith.level (Proof.MlDsa.X86_64.Verify.primsWith v.arith.code) Spec.MlDsa.mlDsa44
    verified := Proof.MlDsa.X86_64.FnScrub.preparePublic44_scrubbed v.arith
    spSafe := Proof.MlDsa.X86_64.FnScrub.preparePublic44_spSafe v.arith },
  Spec.MlDsa.prepareSecretKey44Api.artifact X86_64.target {
    suffix := v.arith.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepareSecret v.arith.level (Proof.MlDsa.X86_64.Verify.primsWith v.arith.code) Spec.MlDsa.mlDsa44
    verified := Proof.MlDsa.X86_64.FnScrub.prepareSecret44_scrubbed v.arith
    spSafe := Proof.MlDsa.X86_64.FnScrub.prepareSecret44_spSafe v.arith },
  Spec.MlDsa.preparePublicKey65Api.artifact X86_64.target {
    suffix := v.arith.code.sfx
    code := Impl.MlDsa.X86_64.Fn.preparePublic v.arith.level (Proof.MlDsa.X86_64.Verify.primsWith v.arith.code) Spec.MlDsa.mlDsa65
    verified := Proof.MlDsa.X86_64.FnScrub.preparePublic65_scrubbed v.arith
    spSafe := Proof.MlDsa.X86_64.FnScrub.preparePublic65_spSafe v.arith },
  Spec.MlDsa.prepareSecretKey65Api.artifact X86_64.target {
    suffix := v.arith.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepareSecret v.arith.level (Proof.MlDsa.X86_64.Verify.primsWith v.arith.code) Spec.MlDsa.mlDsa65
    verified := Proof.MlDsa.X86_64.FnScrub.prepareSecret65_scrubbed v.arith
    spSafe := Proof.MlDsa.X86_64.FnScrub.prepareSecret65_spSafe v.arith },
  Spec.MlDsa.preparePublicKey87Api.artifact X86_64.target {
    suffix := v.arith.code.sfx
    code := Impl.MlDsa.X86_64.Fn.preparePublic v.arith.level (Proof.MlDsa.X86_64.Verify.primsWith v.arith.code) Spec.MlDsa.mlDsa87
    verified := Proof.MlDsa.X86_64.FnScrub.preparePublic87_scrubbed v.arith
    spSafe := Proof.MlDsa.X86_64.FnScrub.preparePublic87_spSafe v.arith },
  Spec.MlDsa.prepareSecretKey87Api.artifact X86_64.target {
    suffix := v.arith.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepareSecret v.arith.level (Proof.MlDsa.X86_64.Verify.primsWith v.arith.code) Spec.MlDsa.mlDsa87
    verified := Proof.MlDsa.X86_64.FnScrub.prepareSecret87_scrubbed v.arith
    spSafe := Proof.MlDsa.X86_64.FnScrub.prepareSecret87_spSafe v.arith }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.samplerFreeVariants.flatMap fun v => artifactsFor v

end VG.Artifacts.MlDsa.X86_64.PreparedKey

-- ML-DSA (FIPS 204) on x86-64: signing
namespace VG.Artifacts.MlDsa.X86_64.Sign

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.sign44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 0
    verified := Proof.MlDsa.X86_64.SignScrub.sign44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.sign44_spSafe v k },
  Spec.MlDsa.sign65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 0
    verified := Proof.MlDsa.X86_64.SignScrub.sign65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.sign65_spSafe v k },
  Spec.MlDsa.sign87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 0
    verified := Proof.MlDsa.X86_64.SignScrub.sign87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.sign87_spSafe v k },
  Spec.MlDsa.preparedSign44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 1
    verified := Proof.MlDsa.X86_64.SignScrub.preparedSign44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.preparedSign44_spSafe v k },
  Spec.MlDsa.preparedSign65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 1
    verified := Proof.MlDsa.X86_64.SignScrub.preparedSign65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.preparedSign65_spSafe v k },
  Spec.MlDsa.preparedSign87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 1
    verified := Proof.MlDsa.X86_64.SignScrub.preparedSign87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.preparedSign87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.Sign

-- ML-DSA (FIPS 204) on x86-64: signing messages
namespace VG.Artifacts.MlDsa.X86_64.SignMessage

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.signMessage44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 0
    verified := Proof.MlDsa.X86_64.SignScrub.signMessage44_scrubbed v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.signMessage44_spSafe v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.signMessage65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 0
    verified := Proof.MlDsa.X86_64.SignScrub.signMessage65_scrubbed v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.signMessage65_spSafe v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.signMessage87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 0
    verified := Proof.MlDsa.X86_64.SignScrub.signMessage87_scrubbed v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.signMessage87_spSafe v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.preparedSignMessage44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_prepared_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 1
    verified := Proof.MlDsa.X86_64.SignScrub.preparedSignMessage44_scrubbed v k ("vg_mldsa44_sign_message_prepared_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.preparedSignMessage44_spSafe v k ("vg_mldsa44_sign_message_prepared_core" ++ v.code.sfx) },
  Spec.MlDsa.preparedSignMessage65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_prepared_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 1
    verified := Proof.MlDsa.X86_64.SignScrub.preparedSignMessage65_scrubbed v k ("vg_mldsa65_sign_message_prepared_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.preparedSignMessage65_spSafe v k ("vg_mldsa65_sign_message_prepared_core" ++ v.code.sfx) },
  Spec.MlDsa.preparedSignMessage87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_prepared_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 1
    verified := Proof.MlDsa.X86_64.SignScrub.preparedSignMessage87_scrubbed v k ("vg_mldsa87_sign_message_prepared_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.preparedSignMessage87_spSafe v k ("vg_mldsa87_sign_message_prepared_core" ++ v.code.sfx) }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.SignMessage

-- ML-DSA (FIPS 204) on x86-64: signing messages deterministically
namespace VG.Artifacts.MlDsa.X86_64.SignMessageDeterministic

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.signMessageDeterministic44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 0
    verified := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic44_scrubbed v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic44_spSafe v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.signMessageDeterministic65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 0
    verified := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic65_scrubbed v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic65_spSafe v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.signMessageDeterministic87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 0
    verified := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic87_scrubbed v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic87_spSafe v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.preparedSignMessageDeterministic44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_prepared_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 1
    verified := Proof.MlDsa.X86_64.DetScrub.preparedSignMessageDeterministic44_scrubbed v k ("vg_mldsa44_sign_message_prepared_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.preparedSignMessageDeterministic44_spSafe v k ("vg_mldsa44_sign_message_prepared_core" ++ v.code.sfx) },
  Spec.MlDsa.preparedSignMessageDeterministic65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_prepared_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 1
    verified := Proof.MlDsa.X86_64.DetScrub.preparedSignMessageDeterministic65_scrubbed v k ("vg_mldsa65_sign_message_prepared_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.preparedSignMessageDeterministic65_spSafe v k ("vg_mldsa65_sign_message_prepared_core" ++ v.code.sfx) },
  Spec.MlDsa.preparedSignMessageDeterministic87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_prepared_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 1
    verified := Proof.MlDsa.X86_64.DetScrub.preparedSignMessageDeterministic87_scrubbed v k ("vg_mldsa87_sign_message_prepared_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.preparedSignMessageDeterministic87_spSafe v k ("vg_mldsa87_sign_message_prepared_core" ++ v.code.sfx) }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.SignMessageDeterministic

-- ML-DSA (FIPS 204) on x86-64: verification
namespace VG.Artifacts.MlDsa.X86_64.Verify

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.verify44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 0
    verified := Proof.MlDsa.X86_64.VerifyScrub.verify44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verify44_spSafe v k },
  Spec.MlDsa.verify65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 0
    verified := Proof.MlDsa.X86_64.VerifyScrub.verify65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verify65_spSafe v k },
  Spec.MlDsa.verify87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 0
    verified := Proof.MlDsa.X86_64.VerifyScrub.verify87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verify87_spSafe v k },
  Spec.MlDsa.preparedVerify44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_prepared_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 1
    verified := Proof.MlDsa.X86_64.VerifyScrub.preparedVerify44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.preparedVerify44_spSafe v k },
  Spec.MlDsa.preparedVerify65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_prepared_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 1
    verified := Proof.MlDsa.X86_64.VerifyScrub.preparedVerify65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.preparedVerify65_spSafe v k },
  Spec.MlDsa.preparedVerify87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_prepared_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 1
    verified := Proof.MlDsa.X86_64.VerifyScrub.preparedVerify87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.preparedVerify87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.Verify

-- ML-DSA (FIPS 204) on x86-64: verifying messages
namespace VG.Artifacts.MlDsa.X86_64.VerifyMessageCached

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.verifyMessageCached44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_cached_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 0
    verified := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage44_spSafe v k },
  Spec.MlDsa.verifyMessageCached65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_cached_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 0
    verified := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage65_spSafe v k },
  Spec.MlDsa.verifyMessageCached87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_cached_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 0
    verified := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage87_spSafe v k },
  Spec.MlDsa.preparedVerifyMessage44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_prepared_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 1
    verified := Proof.MlDsa.X86_64.VerifyScrub.preparedVerifyMessage44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.preparedVerifyMessage44_spSafe v k },
  Spec.MlDsa.preparedVerifyMessage65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_prepared_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 1
    verified := Proof.MlDsa.X86_64.VerifyScrub.preparedVerifyMessage65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.preparedVerifyMessage65_spSafe v k },
  Spec.MlDsa.preparedVerifyMessage87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_prepared_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 1
    verified := Proof.MlDsa.X86_64.VerifyScrub.preparedVerifyMessage87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.preparedVerifyMessage87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.VerifyMessageCached

-- ML-DSA (FIPS 204) on x86-64: the hash of the public key
namespace VG.Artifacts.MlDsa.X86_64.PkTr

open VG

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.Keccak.X86_64.variants.flatMap fun (v : Proof.Sha3.X86_64.Scrub.Variant) => [
    Spec.MlDsa.pkTr44Api.artifact X86_64.target {
      suffix := v.callee.suffix
      code := Impl.MlDsa.X86_64.Fn.pkTr v.callee Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.X86_64.FnScrub.pkTr44_scrubbed v
      spSafe := Proof.MlDsa.X86_64.FnScrub.pkTr44_spSafe v },
    Spec.MlDsa.pkTr65Api.artifact X86_64.target {
      suffix := v.callee.suffix
      code := Impl.MlDsa.X86_64.Fn.pkTr v.callee Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.X86_64.FnScrub.pkTr65_scrubbed v
      spSafe := Proof.MlDsa.X86_64.FnScrub.pkTr65_spSafe v },
    Spec.MlDsa.pkTr87Api.artifact X86_64.target {
      suffix := v.callee.suffix
      code := Impl.MlDsa.X86_64.Fn.pkTr v.callee Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.X86_64.FnScrub.pkTr87_scrubbed v
      spSafe := Proof.MlDsa.X86_64.FnScrub.pkTr87_spSafe v }]

end VG.Artifacts.MlDsa.X86_64.PkTr

namespace VG.Artifacts.MlDsa.X86_64

public def artifacts : List (Artifact X86_64.target) :=
  KeyGen.artifacts ++
  PkTr.artifacts ++
  PreparedKey.artifacts ++
  Sign.artifacts ++
  SignMessage.artifacts ++
  SignMessageDeterministic.artifacts ++
  Verify.artifacts ++
  VerifyMessageCached.artifacts

spec_apis artifacts

end VG.Artifacts.MlDsa.X86_64
