module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Impl.MlDsa.X86_64.Fn
import VerifiedGarbage.Impl.MlDsa.X86_64.Deterministic
import VerifiedGarbage.Proof.MlDsa.X86_64.DetScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.FnScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.SignScrub
import VerifiedGarbage.Proof.MlDsa.X86_64.VerifyScrub
import VerifiedGarbage.Proof.Variants.MlDsaArith.X86_64
import VerifiedGarbage.Proof.Variants.Keccak.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-DSA (FIPS 204) on x86-64 -/

-- ML-DSA (FIPS 204) on x86-64: key generation
namespace VG.Artifacts.MlDsa.X86_64.KeyGen

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) (s : String) : List (Artifact X86_64.target) := [
  Spec.MlDsa.keyGen44Api.artifact X86_64.target {
    suffix := v.keyGenSfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa44_keygen_shared" (v.level.join k.callee.vec) v.code k.callee Spec.MlDsa.mlDsa44
    verified := Proof.MlDsa.X86_64.FnScrub.keyGen44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.FnScrub.keyGen44_spSafe v k },
  Spec.MlDsa.keyGen65Api.artifact X86_64.target {
    suffix := v.keyGenSfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa65_keygen_shared" (v.level.join k.callee.vec) v.code k.callee Spec.MlDsa.mlDsa65
    verified := Proof.MlDsa.X86_64.FnScrub.keyGen65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.FnScrub.keyGen65_spSafe v k },
  Spec.MlDsa.keyGen87Api.artifact X86_64.target {
    suffix := v.keyGenSfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa87_keygen_shared" (v.level.join k.callee.vec) v.code k.callee Spec.MlDsa.mlDsa87
    verified := Proof.MlDsa.X86_64.FnScrub.keyGen87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.FnScrub.keyGen87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.keyGen.flatMap fun (v, k, s) => artifactsFor v k s

end VG.Artifacts.MlDsa.X86_64.KeyGen

-- ML-DSA (FIPS 204) on x86-64: preparing keys
namespace VG.Artifacts.MlDsa.X86_64.PreparedKey

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) : List (Artifact X86_64.target) := [
  Spec.MlDsa.preparePublicKeyMatrix44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_verifying_key_matrix_shared" v.level (Proof.MlDsa.X86_64.Verify.primsWith v.code) Spec.MlDsa.mlDsa44 .verifying
    verified := Proof.MlDsa.X86_64.FnScrub.preparePublic44_scrubbed v
    spSafe := Proof.MlDsa.X86_64.FnScrub.preparePublic44_spSafe v },
  Spec.MlDsa.prepareSecretKeyMatrix44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_signing_key_matrix_shared" v.level (Proof.MlDsa.X86_64.Verify.primsWith v.code) Spec.MlDsa.mlDsa44 .signing
    verified := Proof.MlDsa.X86_64.FnScrub.prepareSecret44_scrubbed v
    spSafe := Proof.MlDsa.X86_64.FnScrub.prepareSecret44_spSafe v
    publicOutOk := Proof.MlDsa.X86_64.FnScrub.prepareSecret44_public v },
  Spec.MlDsa.preparePublicKeyMatrix65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_verifying_key_matrix_shared" v.level (Proof.MlDsa.X86_64.Verify.primsWith v.code) Spec.MlDsa.mlDsa65 .verifying
    verified := Proof.MlDsa.X86_64.FnScrub.preparePublic65_scrubbed v
    spSafe := Proof.MlDsa.X86_64.FnScrub.preparePublic65_spSafe v },
  Spec.MlDsa.prepareSecretKeyMatrix65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_signing_key_matrix_shared" v.level (Proof.MlDsa.X86_64.Verify.primsWith v.code) Spec.MlDsa.mlDsa65 .signing
    verified := Proof.MlDsa.X86_64.FnScrub.prepareSecret65_scrubbed v
    spSafe := Proof.MlDsa.X86_64.FnScrub.prepareSecret65_spSafe v
    publicOutOk := Proof.MlDsa.X86_64.FnScrub.prepareSecret65_public v },
  Spec.MlDsa.preparePublicKeyMatrix87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_verifying_key_matrix_shared" v.level (Proof.MlDsa.X86_64.Verify.primsWith v.code) Spec.MlDsa.mlDsa87 .verifying
    verified := Proof.MlDsa.X86_64.FnScrub.preparePublic87_scrubbed v
    spSafe := Proof.MlDsa.X86_64.FnScrub.preparePublic87_spSafe v },
  Spec.MlDsa.prepareSecretKeyMatrix87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_signing_key_matrix_shared" v.level (Proof.MlDsa.X86_64.Verify.primsWith v.code) Spec.MlDsa.mlDsa87 .signing
    verified := Proof.MlDsa.X86_64.FnScrub.prepareSecret87_scrubbed v
    spSafe := Proof.MlDsa.X86_64.FnScrub.prepareSecret87_spSafe v
    publicOutOk := Proof.MlDsa.X86_64.FnScrub.prepareSecret87_public v }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.variants.flatMap fun v => artifactsFor v

end VG.Artifacts.MlDsa.X86_64.PreparedKey

-- ML-DSA (FIPS 204) on x86-64: signing
namespace VG.Artifacts.MlDsa.X86_64.Sign

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) : List (Artifact X86_64.target) := [
  Spec.MlDsa.sign44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 .encoded
    verified := Proof.MlDsa.X86_64.SignScrub.sign44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.sign44_spSafe v k
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.sign44_public v k },
  Spec.MlDsa.sign65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 .encoded
    verified := Proof.MlDsa.X86_64.SignScrub.sign65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.sign65_spSafe v k
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.sign65_public v k },
  Spec.MlDsa.sign87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 .encoded
    verified := Proof.MlDsa.X86_64.SignScrub.sign87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.sign87_spSafe v k
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.sign87_public v k },
  Spec.MlDsa.matrixSign44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 .matrix
    verified := Proof.MlDsa.X86_64.SignScrub.matrixSign44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.matrixSign44_spSafe v k
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.matrixSign44_public v k },
  Spec.MlDsa.matrixSign65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 .matrix
    verified := Proof.MlDsa.X86_64.SignScrub.matrixSign65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.matrixSign65_spSafe v k
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.matrixSign65_public v k },
  Spec.MlDsa.matrixSign87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signEntry (v.level.join k.callee.vec) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 .matrix
    verified := Proof.MlDsa.X86_64.SignScrub.matrixSign87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.SignScrub.matrixSign87_spSafe v k
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.matrixSign87_public v k }]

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
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 .encoded
    verified := Proof.MlDsa.X86_64.SignScrub.signMessage44_scrubbed v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.signMessage44_spSafe v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.signMessage44_public v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.signMessage65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 .encoded
    verified := Proof.MlDsa.X86_64.SignScrub.signMessage65_scrubbed v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.signMessage65_spSafe v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.signMessage65_public v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.signMessage87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 .encoded
    verified := Proof.MlDsa.X86_64.SignScrub.signMessage87_scrubbed v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.signMessage87_spSafe v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.signMessage87_public v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx) },
  Spec.MlDsa.matrixSignMessage44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 .matrix
    verified := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage44_scrubbed v k ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage44_spSafe v k ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage44_public v k ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx) },
  Spec.MlDsa.matrixSignMessage65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 .matrix
    verified := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage65_scrubbed v k ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage65_spSafe v k ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage65_public v k ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx) },
  Spec.MlDsa.matrixSignMessage87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Fn.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 .matrix
    verified := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage87_scrubbed v k ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage87_spSafe v k ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.SignScrub.matrixSignMessage87_public v k ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx) }]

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
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 .encoded ("vg_mldsa44_sign_message_deterministic_body" ++ v.code.sfx)
    verified := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic44_scrubbed v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx) ("vg_mldsa44_sign_message_deterministic_body" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic44_spSafe v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx) ("vg_mldsa44_sign_message_deterministic_body" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic44_public v k ("vg_mldsa44_sign_message_core" ++ v.code.sfx) ("vg_mldsa44_sign_message_deterministic_body" ++ v.code.sfx) },
  Spec.MlDsa.signMessageDeterministic65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 .encoded ("vg_mldsa65_sign_message_deterministic_body" ++ v.code.sfx)
    verified := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic65_scrubbed v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx) ("vg_mldsa65_sign_message_deterministic_body" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic65_spSafe v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx) ("vg_mldsa65_sign_message_deterministic_body" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic65_public v k ("vg_mldsa65_sign_message_core" ++ v.code.sfx) ("vg_mldsa65_sign_message_deterministic_body" ++ v.code.sfx) },
  Spec.MlDsa.signMessageDeterministic87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 .encoded ("vg_mldsa87_sign_message_deterministic_body" ++ v.code.sfx)
    verified := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic87_scrubbed v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx) ("vg_mldsa87_sign_message_deterministic_body" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic87_spSafe v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx) ("vg_mldsa87_sign_message_deterministic_body" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.DetScrub.signMessageDeterministic87_public v k ("vg_mldsa87_sign_message_core" ++ v.code.sfx) ("vg_mldsa87_sign_message_deterministic_body" ++ v.code.sfx) },
  Spec.MlDsa.matrixSignMessageDeterministic44Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa44" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa44 .matrix ("vg_mldsa44_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    verified := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic44_scrubbed v k ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa44_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic44_spSafe v k ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa44_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic44_public v k ("vg_mldsa44_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa44_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx) },
  Spec.MlDsa.matrixSignMessageDeterministic65Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa65" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa65 .matrix ("vg_mldsa65_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    verified := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic65_scrubbed v k ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa65_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic65_spSafe v k ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa65_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic65_public v k ("vg_mldsa65_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa65_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx) },
  Spec.MlDsa.matrixSignMessageDeterministic87Api.artifact X86_64.target {
    suffix := v.code.sfx
    code := Impl.MlDsa.X86_64.Deterministic.signMessage (v.level.join k.callee.vec) ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ v.code.sfx) (Proof.MlDsa.signWithCacheName "mldsa87" ++ "_body") (Proof.MlDsa.X86_64.Sign.primsWith v.code true k.callee) Spec.MlDsa.mlDsa87 .matrix ("vg_mldsa87_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    verified := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic87_scrubbed v k ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa87_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    spSafe := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic87_spSafe v k ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa87_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx)
    publicOutOk := Proof.MlDsa.X86_64.DetScrub.matrixSignMessageDeterministic87_public v k ("vg_mldsa87_sign_message_prepared_matrix_core" ++ v.code.sfx) ("vg_mldsa87_sign_message_prepared_deterministic_matrix_body" ++ v.code.sfx) }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.withKeccak.flatMap fun (v, k) => artifactsFor v k

end VG.Artifacts.MlDsa.X86_64.SignMessageDeterministic

-- ML-DSA (FIPS 204) on x86-64: verification
namespace VG.Artifacts.MlDsa.X86_64.Verify

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) (s : String) : List (Artifact X86_64.target) := [
  Spec.MlDsa.verify44Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 .encoded
    verified := Proof.MlDsa.X86_64.VerifyScrub.verify44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verify44_spSafe v k },
  Spec.MlDsa.verify65Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 .encoded
    verified := Proof.MlDsa.X86_64.VerifyScrub.verify65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verify65_spSafe v k },
  Spec.MlDsa.verify87Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 .encoded
    verified := Proof.MlDsa.X86_64.VerifyScrub.verify87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verify87_spSafe v k },
  Spec.MlDsa.matrixVerify44Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa44_verify_prepared_matrix_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 .matrix
    verified := Proof.MlDsa.X86_64.VerifyScrub.matrixVerify44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.matrixVerify44_spSafe v k },
  Spec.MlDsa.matrixVerify65Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa65_verify_prepared_matrix_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 .matrix
    verified := Proof.MlDsa.X86_64.VerifyScrub.matrixVerify65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.matrixVerify65_spSafe v k },
  Spec.MlDsa.matrixVerify87Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyEntry "vg_mldsa87_verify_prepared_matrix_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 .matrix
    verified := Proof.MlDsa.X86_64.VerifyScrub.matrixVerify87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.matrixVerify87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.verify.flatMap fun (v, k, s) => artifactsFor v k s

end VG.Artifacts.MlDsa.X86_64.Verify

-- ML-DSA (FIPS 204) on x86-64: verifying messages
namespace VG.Artifacts.MlDsa.X86_64.VerifyMessageCached

open VG
open VG.Proof.MlDsa.X86_64 (ArithImpl)

def artifactsFor (v : ArithImpl) (k : Proof.Sha3.X86_64.Scrub.Variant) (s : String) : List (Artifact X86_64.target) := [
  Spec.MlDsa.verifyMessageCached44Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_cached_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 .encoded
    verified := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage44_spSafe v k },
  Spec.MlDsa.verifyMessageCached65Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_cached_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 .encoded
    verified := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage65_spSafe v k },
  Spec.MlDsa.verifyMessageCached87Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_cached_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 .encoded
    verified := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.verifyMessage87_spSafe v k },
  Spec.MlDsa.matrixVerifyMessage44Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa44_verify_message_prepared_matrix_shared" "vg_mldsa44_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa44 .matrix
    verified := Proof.MlDsa.X86_64.VerifyScrub.matrixVerifyMessage44_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.matrixVerifyMessage44_spSafe v k },
  Spec.MlDsa.matrixVerifyMessage65Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa65_verify_message_prepared_matrix_shared" "vg_mldsa65_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa65 .matrix
    verified := Proof.MlDsa.X86_64.VerifyScrub.matrixVerifyMessage65_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.matrixVerifyMessage65_spSafe v k },
  Spec.MlDsa.matrixVerifyMessage87Api.artifact X86_64.target {
    suffix := v.code.sfx ++ s
    notWith := k.callee.notWith
    code := Impl.MlDsa.X86_64.Fn.verifyMessage "vg_mldsa87_verify_message_prepared_matrix_shared" "vg_mldsa87_verify_with_cache_shared" (v.level.join k.callee.vec) (Proof.MlDsa.X86_64.Verify.primsWith v.code k.callee) Spec.MlDsa.mlDsa87 .matrix
    verified := Proof.MlDsa.X86_64.VerifyScrub.matrixVerifyMessage87_scrubbed v k
    spSafe := Proof.MlDsa.X86_64.VerifyScrub.matrixVerifyMessage87_spSafe v k }]

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.MlDsaArith.X86_64.verify.flatMap fun (v, k, s) => artifactsFor v k s

end VG.Artifacts.MlDsa.X86_64.VerifyMessageCached

-- ML-DSA (FIPS 204) on x86-64: the hash of the public key
namespace VG.Artifacts.MlDsa.X86_64.PkTr

open VG

def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.Keccak.X86_64.variants.flatMap fun (v : Proof.Sha3.X86_64.Scrub.Variant) => [
    Spec.MlDsa.pkTr44Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.MlDsa.X86_64.Fn.pkTr v.callee Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.X86_64.FnScrub.pkTr44_scrubbed v
      spSafe := Proof.MlDsa.X86_64.FnScrub.pkTr44_spSafe v },
    Spec.MlDsa.pkTr65Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.MlDsa.X86_64.Fn.pkTr v.callee Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.X86_64.FnScrub.pkTr65_scrubbed v
      spSafe := Proof.MlDsa.X86_64.FnScrub.pkTr65_spSafe v },
    Spec.MlDsa.pkTr87Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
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
