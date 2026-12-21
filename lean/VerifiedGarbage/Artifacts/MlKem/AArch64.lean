module

public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Frame.AArch64.Frames
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.Matrix
import VerifiedGarbage.Proof.MlKem.AArch64.Scrub
import VerifiedGarbage.Proof.MlKem.AArch64.Residue
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Inst
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.QualifiedName
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-KEM (FIPS 203) on AArch64 -/

namespace VG.Artifacts.MlKem.AArch64

open VG.Proof.MlKem.AArch64.FixedHash.Inst (parts)

/-- ML-KEM-768 and ML-KEM-1024, for each pair of Keccak implementations
(`FixedHash.Inst.variants`): paired sampling and fused arithmetic, calling
the two- and three-state functions of `x2` and the single-state permutation
of `v`. -/
public def artifactsFor (frames : Impl.Frame.AArch64.Frames) : List (Artifact AArch64.target) :=
  [Spec.MlKem.checkEkApi.artifact AArch64.target {
    code := Impl.MlKem.AArch64.Fn.checkEk
    verified := Proof.MlKem.AArch64.Residue.checkEk_scrubbed }] ++
  (VG.Proof.MlKem.AArch64.FixedHash.Inst.variants.flatMap fun (x2, v) => [
    Spec.MlKem.encapsApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.encaps_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.encaps_public x2 v frames },
    Spec.MlKem.encapsHApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.encapsH_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.encapsH_public x2 v frames },
    Spec.MlKem.keyGenMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.keyGenM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.keyGenMatrix_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.keyGenMatrix_public x2 v frames },
    Spec.MlKem.decapsMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.decapsM (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.decapsMatrix_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.decapsMatrix_public x2 v frames },
    Spec.MlKem1024.encapsApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.encaps1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.encaps1024_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.encaps1024_public x2 v frames },
    Spec.MlKem1024.encapsHApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.encapsH1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.encapsH1024_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.encapsH1024_public x2 v frames },
    Spec.MlKem1024.keyGenMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.keyGenM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.keyGenMatrix1024_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.keyGenMatrix1024_public x2 v frames },
    Spec.MlKem1024.decapsMatrixApi.artifact AArch64.target {
      suffix := qualifiedName "" (parts x2 v)
      vendor := v.vendor
      code := Impl.MlKem.AArch64.Fn.decapsM1024 (qualifiedName "" (parts x2 v)) x2.sha3 v.callee frames
      verified := Proof.MlKem.AArch64.Scrub.decapsMatrix1024_scrubbed x2 v frames
      publicOutOk := Proof.MlKem.AArch64.Scrub.decapsMatrix1024_public x2 v frames }]) ++
  [Spec.MlKem1024.checkEkApi.artifact AArch64.target {
    code := Impl.MlKem.AArch64.Fn.checkEk1024
    verified := Proof.MlKem.AArch64.Residue.checkEk1024_scrubbed }]

spec_apis artifactsFor

/-- The functions in Rust's frames. -/
public def artifacts : List (Artifact AArch64.target) := artifactsFor .rust

spec_apis artifacts

end VG.Artifacts.MlKem.AArch64
