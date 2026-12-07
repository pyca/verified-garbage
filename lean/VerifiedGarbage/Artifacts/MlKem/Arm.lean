module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.Matrix
import VerifiedGarbage.Proof.MlKem.Arm.Scrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-KEM (FIPS 203) on ARMv7 -/

namespace VG.Artifacts.MlKem.Arm

public def artifacts : List (Artifact Arm.target) := [
  Spec.MlKem.keyGenApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.keyGen
    verified := Proof.MlKem.Arm.Fn.keyGen
    publicOutOk := Proof.MlKem.Arm.Fn.keyGen_public },
  Spec.MlKem.encapsApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.encaps
    verified := Proof.MlKem.Arm.Fn.encaps
    publicOutOk := Proof.MlKem.Arm.Fn.encaps_public },
  Spec.MlKem.encapsHApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.encapsH
    verified := Proof.MlKem.Arm.Fn.encapsH
    publicOutOk := Proof.MlKem.Arm.Fn.encapsH_public },
  Spec.MlKem.decapsApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.decaps
    verified := Proof.MlKem.Arm.Fn.decaps
    publicOutOk := Proof.MlKem.Arm.Fn.decaps_public },
  Spec.MlKem.keyGenMatrixApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.keyGen
    verified := Proof.MlKem.Arm.Fn.keyGenMatrix
    publicOutOk := Proof.MlKem.Arm.Fn.keyGenMatrix_public },
  Spec.MlKem.decapsMatrixApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.decaps
    verified := Proof.MlKem.Arm.Fn.decapsMatrix
    publicOutOk := Proof.MlKem.Arm.Fn.decapsMatrix_public },
  Spec.MlKem.checkEkApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.checkEk
    verified := Proof.MlKem.Arm.Fn.checkEk },
  Spec.MlKem1024.checkEkApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.checkEk1024
    verified := Proof.MlKem.Arm.Fn.checkEk1024 },
  Spec.MlKem1024.keyGenApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.keyGen1024
    verified := Proof.MlKem.Arm.Fn.keyGen1024
    publicOutOk := Proof.MlKem.Arm.Fn.keyGen1024_public },
  Spec.MlKem1024.encapsApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.encaps1024
    verified := Proof.MlKem.Arm.Fn.encaps1024
    publicOutOk := Proof.MlKem.Arm.Fn.encaps1024_public },
  Spec.MlKem1024.encapsHApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.encapsH1024
    verified := Proof.MlKem.Arm.Fn.encapsH1024
    publicOutOk := Proof.MlKem.Arm.Fn.encapsH1024_public },
  Spec.MlKem1024.decapsApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.decaps1024
    verified := Proof.MlKem.Arm.Fn.decaps1024
    publicOutOk := Proof.MlKem.Arm.Fn.decaps1024_public },
  Spec.MlKem1024.keyGenMatrixApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.keyGen1024
    verified := Proof.MlKem.Arm.Fn.keyGenMatrix1024
    publicOutOk := Proof.MlKem.Arm.Fn.keyGenMatrix1024_public },
  Spec.MlKem1024.decapsMatrixApi.artifact Arm.target {
    code := Impl.MlKem.Arm.Fn.decaps1024
    verified := Proof.MlKem.Arm.Fn.decapsMatrix1024
    publicOutOk := Proof.MlKem.Arm.Fn.decapsMatrix1024_public }]

spec_apis artifacts

end VG.Artifacts.MlKem.Arm
