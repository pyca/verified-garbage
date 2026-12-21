module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.Ecdh.P384
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Matrix
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.EcKey.AArch64.P384.Verified
import VerifiedGarbage.Proof.EcKey.AArch64.P521.Verified
import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Verified
import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.P384
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.P521
import VerifiedGarbage.Proof.P384.AArch64.Law
import VerifiedGarbage.Proof.P521.AArch64.Law
import VerifiedGarbage.Proof.P384.GTable9
import VerifiedGarbage.Proof.P521.GTable9
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.MlKem.AArch64.Scrub
import VerifiedGarbage.Proof.MlKem.AArch64.Residue
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Inst
import VerifiedGarbage.Proof.Framework.QualifiedName
import VerifiedGarbage.Proof.MlDsa.AArch64.Scrub
import VerifiedGarbage.Proof.Variants.Keccak.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # The functions of the Go module on arm64 -/

namespace VG.Artifacts.Go.AArch64Go

/-- The NIST curves' functions, in stack frames of Go's. -/
def nistec : List (Artifact AArch64.target) := [
  Spec.EcKey.P384.publicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyP384.go
    verified := Proof.EcKey.AArch64.P384.pk_scrubbed.go Proof.P384.AArch64.hasLaw.law Proof.P384.AArch64.hasLaw.prime Proof.P384.AArch64.hasLaw.inv },
  Spec.EcKey.P521.publicKeyApi.artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyP521.go
    verified := Proof.EcKey.AArch64.P521.pk_scrubbed.go Proof.P521.AArch64.hasLaw.law Proof.P521.AArch64.hasLaw.prime Proof.P521.AArch64.hasLaw.inv },
  Spec.Ecdh.P384.exchangeApi.artifact AArch64.target {
    code := Impl.Ecdh.AArch64.Fn.exchangeP384.go
    verified := Proof.Ecdh.AArch64.P384.exchange_scrubbed.go Proof.P384.AArch64.hasLaw.law Proof.P384.AArch64.hasLaw.inv Proof.P384.AArch64.hasLaw.prime Proof.P384.AArch64.hasLaw.killed },
  Spec.Ecdh.P521.exchangeApi.artifact AArch64.target {
    code := Impl.Ecdh.AArch64.Fn.exchangeP521.go
    verified := Proof.Ecdh.AArch64.P521.exchange_scrubbed.go Proof.P521.AArch64.hasLaw.law Proof.P521.AArch64.hasLaw.inv Proof.P521.AArch64.hasLaw.prime Proof.P521.AArch64.hasLaw.killed },
  Spec.Ecdsa.P384.verifyHashApi.artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384.go
    verified := Proof.Ecdsa.Rfc6979.AArch64.p384Verify.go Proof.P384.AArch64.hasLaw.law Proof.P384.AArch64.hasLaw.prime Proof.P384.AArch64.hasLaw.inv (Proof.P384.gtabOk9 Proof.P384.AArch64.hasLaw.law) },
  Spec.Ecdsa.P521.verifyHashApi.artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP521.go
    verified := Proof.Ecdsa.Rfc6979.AArch64.p521Verify.go Proof.P521.AArch64.hasLaw.law Proof.P521.AArch64.hasLaw.prime Proof.P521.AArch64.hasLaw.inv (Proof.P521.gtabOk9 Proof.P521.AArch64.hasLaw.law) }]

spec_apis nistec

/-- ML-KEM-768's check of a public key. -/
def mlkemCheckEk : List (Artifact AArch64.target) := [
  Spec.MlKem.checkEkApi.artifact AArch64.target {
    code := Impl.MlKem.AArch64.Fn.checkEk
    verified := Proof.MlKem.AArch64.Residue.checkEk_scrubbed }]

spec_apis mlkemCheckEk

/-- ML-KEM, in stack frames of Go's. -/
def mlkem : List (Artifact AArch64.target) :=
  Proof.MlKem.AArch64.FixedHash.Inst.variants.flatMap fun (v : Proof.MlKem.AArch64.FixedHash.Inst.Pair) => [
    Spec.MlKem.encapsApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.encaps_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.encaps_public v.1 v.2 (go := true) },
    Spec.MlKem.encapsHApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.encapsH_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.encapsH_public v.1 v.2 (go := true) },
    Spec.MlKem.keyGenMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.keyGenMatrix_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.keyGenMatrix_public v.1 v.2 (go := true) },
    Spec.MlKem.decapsMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.decapsMatrix_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.decapsMatrix_public v.1 v.2 (go := true) },
    Spec.MlKem1024.encapsApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.encaps1024_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.encaps1024_public v.1 v.2 (go := true) },
    Spec.MlKem1024.encapsHApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.encapsH1024_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.encapsH1024_public v.1 v.2 (go := true) },
    Spec.MlKem1024.keyGenMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.keyGenMatrix1024_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.keyGenMatrix1024_public v.1 v.2 (go := true) },
    Spec.MlKem1024.decapsMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)
      vendor := v.2.vendor
      code := Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (Proof.MlKem.AArch64.FixedHash.Inst.parts v.1 v.2)) v.1.sha3 v.2.callee (go := true)
      verified := Proof.MlKem.AArch64.Scrub.decapsMatrix1024_scrubbed v.1 v.2 (go := true)
      publicOutOk := Proof.MlKem.AArch64.Scrub.decapsMatrix1024_public v.1 v.2 (go := true) }]

spec_apis mlkem

/-- ML-KEM-1024's check of a public key. -/
def mlkem1024CheckEk : List (Artifact AArch64.target) := [
  Spec.MlKem1024.checkEkApi.artifact AArch64.target {
    code := Impl.MlKem.AArch64.Fn.checkEk1024
    verified := Proof.MlKem.AArch64.Residue.checkEk1024_scrubbed }]

spec_apis mlkem1024CheckEk

/-- ML-DSA's key generation, in stack frames of Go's, as the rest. -/
def mldsaKeyGen : List (Artifact AArch64.target) :=
  Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.keyGen44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.keyGen v.callee Spec.MlDsa.mlDsa44 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.keyGen44 v (go := true) },
    Spec.MlDsa.keyGen65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.keyGen v.callee Spec.MlDsa.mlDsa65 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.keyGen65 v (go := true) },
    Spec.MlDsa.keyGen87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.keyGen v.callee Spec.MlDsa.mlDsa87 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.keyGen87 v (go := true) }]

spec_apis mldsaKeyGen

/-- ML-DSA's public-key hashes, which permute one state at a time. -/
def mldsaPkTr : List (Artifact AArch64.target) :=
  Proof.Variants.Keccak.AArch64.variants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.pkTr44Api.artifact AArch64.target {
      suffix := v.callee.suffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.pkTr v.callee Spec.MlDsa.mlDsa44 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.pkTr44 v (go := true) },
    Spec.MlDsa.pkTr65Api.artifact AArch64.target {
      suffix := v.callee.suffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.pkTr v.callee Spec.MlDsa.mlDsa65 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.pkTr65 v (go := true) },
    Spec.MlDsa.pkTr87Api.artifact AArch64.target {
      suffix := v.callee.suffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.pkTr v.callee Spec.MlDsa.mlDsa87 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.pkTr87 v (go := true) }]

spec_apis mldsaPkTr

/-- ML-DSA's preparation of keys. -/
def mldsaPrepare : List (Artifact AArch64.target) := [
    Spec.MlDsa.preparePublicKey44Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.preparePublic Spec.MlDsa.mlDsa44 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.preparePublic44 (go := true) },
    Spec.MlDsa.prepareSecretKey44Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.prepareSecret Spec.MlDsa.mlDsa44 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.prepareSecret44 (go := true) },
    Spec.MlDsa.preparePublicKey65Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.preparePublic Spec.MlDsa.mlDsa65 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.preparePublic65 (go := true) },
    Spec.MlDsa.prepareSecretKey65Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.prepareSecret Spec.MlDsa.mlDsa65 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.prepareSecret65 (go := true) },
    Spec.MlDsa.preparePublicKey87Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.preparePublic Spec.MlDsa.mlDsa87 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.preparePublic87 (go := true) },
    Spec.MlDsa.prepareSecretKey87Api.artifact AArch64.target {
      code := Impl.MlDsa.AArch64.Fn.prepareSecret Spec.MlDsa.mlDsa87 (go := true)
      verified := Proof.MlDsa.AArch64.Fn.prepareSecret87 (go := true) }]

spec_apis mldsaPrepare

/-- ML-DSA's signing of a message representative. -/
def mldsaSign : List (Artifact AArch64.target) :=
  Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.sign44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee Spec.MlDsa.mlDsa44 "mldsa44" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.sign44 v false (go := true) },
    Spec.MlDsa.preparedSign44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee Spec.MlDsa.mlDsa44 "mldsa44" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.sign44 v true (go := true) },
    Spec.MlDsa.sign65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee Spec.MlDsa.mlDsa65 "mldsa65" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.sign65 v false (go := true) },
    Spec.MlDsa.preparedSign65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee Spec.MlDsa.mlDsa65 "mldsa65" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.sign65 v true (go := true) },
    Spec.MlDsa.sign87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee Spec.MlDsa.mlDsa87 "mldsa87" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.sign87 v false (go := true) },
    Spec.MlDsa.preparedSign87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.sign v.callee Spec.MlDsa.mlDsa87 "mldsa87" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.sign87 v true (go := true) }]

spec_apis mldsaSign

/-- ML-DSA's signing of a message. -/
def mldsaSignMessage : List (Artifact AArch64.target) :=
  Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.signMessage44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee Spec.MlDsa.mlDsa44 "mldsa44" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.signMessage44 v false (go := true) },
    Spec.MlDsa.preparedSignMessage44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee Spec.MlDsa.mlDsa44 "mldsa44" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.signMessage44 v true (go := true) },
    Spec.MlDsa.signMessage65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee Spec.MlDsa.mlDsa65 "mldsa65" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.signMessage65 v false (go := true) },
    Spec.MlDsa.preparedSignMessage65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee Spec.MlDsa.mlDsa65 "mldsa65" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.signMessage65 v true (go := true) },
    Spec.MlDsa.signMessage87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee Spec.MlDsa.mlDsa87 "mldsa87" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.signMessage87 v false (go := true) },
    Spec.MlDsa.preparedSignMessage87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.signMessage v.callee Spec.MlDsa.mlDsa87 "mldsa87" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.signMessage87 v true (go := true) }]

spec_apis mldsaSignMessage

/-- ML-DSA's verification of a message representative. -/
def mldsaVerify : List (Artifact AArch64.target) :=
  Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.verify44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee Spec.MlDsa.mlDsa44 "mldsa44" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verify44 v false (go := true) },
    Spec.MlDsa.preparedVerify44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee Spec.MlDsa.mlDsa44 "mldsa44" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verify44 v true (go := true) },
    Spec.MlDsa.verify65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee Spec.MlDsa.mlDsa65 "mldsa65" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verify65 v false (go := true) },
    Spec.MlDsa.preparedVerify65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee Spec.MlDsa.mlDsa65 "mldsa65" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verify65 v true (go := true) },
    Spec.MlDsa.verify87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee Spec.MlDsa.mlDsa87 "mldsa87" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verify87 v false (go := true) },
    Spec.MlDsa.preparedVerify87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verify v.callee Spec.MlDsa.mlDsa87 "mldsa87" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verify87 v true (go := true) }]

spec_apis mldsaVerify

/-- ML-DSA's verification of a message. -/
def mldsaVerifyMessage : List (Artifact AArch64.target) :=
  Proof.Variants.Keccak.AArch64.pairedVariants.flatMap fun (v : Proof.Sha3.AArch64.Permutation) => [
    Spec.MlDsa.verifyMessageCached44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee Spec.MlDsa.mlDsa44 "mldsa44" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage44 v false (go := true) },
    Spec.MlDsa.preparedVerifyMessage44Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee Spec.MlDsa.mlDsa44 "mldsa44" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage44 v true (go := true) },
    Spec.MlDsa.verifyMessageCached65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee Spec.MlDsa.mlDsa65 "mldsa65" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage65 v false (go := true) },
    Spec.MlDsa.preparedVerifyMessage65Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee Spec.MlDsa.mlDsa65 "mldsa65" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage65 v true (go := true) },
    Spec.MlDsa.verifyMessageCached87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee Spec.MlDsa.mlDsa87 "mldsa87" false (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage87 v false (go := true) },
    Spec.MlDsa.preparedVerifyMessage87Api.artifact AArch64.target {
      suffix := v.callee.fnSuffix
      vendor := v.vendor
      code := Impl.MlDsa.AArch64.Fn.verifyMessage v.callee Spec.MlDsa.mlDsa87 "mldsa87" true (go := true)
      verified := Proof.MlDsa.AArch64.Fn.verifyMessage87 v true (go := true) }]

spec_apis mldsaVerifyMessage

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s
    [Spec.EcKey.P384.publicKeyApi, Spec.EcKey.P521.publicKeyApi,
      Spec.Ecdh.P384.exchangeApi, Spec.Ecdh.P521.exchangeApi,
      Spec.Ecdsa.P384.verifyHashApi, Spec.Ecdsa.P521.verifyHashApi,
      Spec.MlKem.checkEkApi, Spec.MlKem.encapsApi, Spec.MlKem.encapsHApi,
      Spec.MlKem.keyGenMatrixApi, Spec.MlKem.decapsMatrixApi,
      Spec.MlKem1024.checkEkApi, Spec.MlKem1024.encapsApi, Spec.MlKem1024.encapsHApi,
      Spec.MlKem1024.keyGenMatrixApi, Spec.MlKem1024.decapsMatrixApi,
      Spec.MlDsa.keyGen44Api, Spec.MlDsa.pkTr44Api, Spec.MlDsa.preparePublicKey44Api,
      Spec.MlDsa.prepareSecretKey44Api, Spec.MlDsa.preparedSign44Api,
      Spec.MlDsa.preparedSignMessage44Api, Spec.MlDsa.preparedVerify44Api,
      Spec.MlDsa.preparedVerifyMessage44Api, Spec.MlDsa.sign44Api, Spec.MlDsa.signMessage44Api,
      Spec.MlDsa.verify44Api, Spec.MlDsa.verifyMessageCached44Api,
      Spec.MlDsa.keyGen65Api, Spec.MlDsa.pkTr65Api, Spec.MlDsa.preparePublicKey65Api,
      Spec.MlDsa.prepareSecretKey65Api, Spec.MlDsa.preparedSign65Api,
      Spec.MlDsa.preparedSignMessage65Api, Spec.MlDsa.preparedVerify65Api,
      Spec.MlDsa.preparedVerifyMessage65Api, Spec.MlDsa.sign65Api, Spec.MlDsa.signMessage65Api,
      Spec.MlDsa.verify65Api, Spec.MlDsa.verifyMessageCached65Api,
      Spec.MlDsa.keyGen87Api, Spec.MlDsa.pkTr87Api, Spec.MlDsa.preparePublicKey87Api,
      Spec.MlDsa.prepareSecretKey87Api, Spec.MlDsa.preparedSign87Api,
      Spec.MlDsa.preparedSignMessage87Api, Spec.MlDsa.preparedVerify87Api,
      Spec.MlDsa.preparedVerifyMessage87Api, Spec.MlDsa.sign87Api, Spec.MlDsa.signMessage87Api,
      Spec.MlDsa.verify87Api, Spec.MlDsa.verifyMessageCached87Api]
    (nistec ++ mlkemCheckEk ++ mlkem ++ mlkem1024CheckEk ++ mldsaKeyGen ++ mldsaPkTr ++ mldsaPrepare ++ mldsaSign ++ mldsaSignMessage ++
      mldsaVerify ++ mldsaVerifyMessage)

spec_apis artifacts

end VG.Artifacts.Go.AArch64Go
