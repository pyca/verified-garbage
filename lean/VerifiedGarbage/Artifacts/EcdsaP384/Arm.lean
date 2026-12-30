module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Ecdsa.Arm.P384.Comb
import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.P384.Comb
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ecdsa.Arm.P384.Scrub
import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
import VerifiedGarbage.Impl.Ecdsa.P384.ArmFn
import VerifiedGarbage.Proof.P384.Arm.Law
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.P384Comb
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over P-384 (FIPS 186-5) on ARMv7 -/

namespace VG.Artifacts.EcdsaP384.Arm

open VG.Proof.P384.Arm (hasLaw)

public def artifacts : List (Artifact Arm.target) := [
  Spec.Ecdsa.P384.verifyHashApi.artifact Arm.target {
    code := Impl.Ecdsa.Arm.Fn.verifyP384 false
    verified := Proof.Ecdsa.Arm.Fn.verifyP384 hasLaw.law false },
  Spec.Ecdsa.P384.verifyHashApi.artifact Arm.target {
    suffix := "_umaal"
    code := Impl.Ecdsa.Arm.Fn.verifyP384 true
    verified := Proof.Ecdsa.Arm.Fn.verifyP384 hasLaw.law true },
  Spec.Ecdsa.Rfc6979.Curves.p384SignApi.artifact Arm.target {
    tables := [("hmac", Proof.HmacTable.Arm.tables Proof.HmacTable.Arm.vars)]
    code := Impl.Ecdsa.Arm.Fn.signP384 (Proof.HmacTable.Arm.fnsOf Proof.HmacTable.Arm.vars) false
    verified := Proof.Ecdsa.Arm.Fn.signP384 hasLaw.law false },
  Spec.Ecdsa.Rfc6979.Curves.p384SignApi.artifact Arm.target {
    suffix := "_umaal"
    tables := [("hmac", Proof.HmacTable.Arm.tables Proof.HmacTable.Arm.vars)]
    code := Impl.Ecdsa.Arm.Fn.signP384 (Proof.HmacTable.Arm.fnsOf Proof.HmacTable.Arm.vars) true
    verified := Proof.Ecdsa.Arm.Fn.signP384 hasLaw.law true }]

spec_apis artifacts

end VG.Artifacts.EcdsaP384.Arm
