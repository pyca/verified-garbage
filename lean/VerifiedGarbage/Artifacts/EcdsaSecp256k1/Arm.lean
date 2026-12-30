module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.Secp256k1
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Secp256k1.CombCT
import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Secp256k1.CombMain
import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.Secp256k1.CombVerified
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ecdsa.Arm.Secp256k1.Scrub
import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
import VerifiedGarbage.Impl.Ecdsa.Secp256k1.ArmFn
import VerifiedGarbage.Proof.Secp256k1.Arm.Law
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Secp256k1Comb
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over secp256k1 (FIPS 186-5) on ARMv7 -/

namespace VG.Artifacts.EcdsaSecp256k1.Arm

open VG.Proof.Secp256k1.Arm (hasLaw)

public def artifacts : List (Artifact Arm.target) := [
  Spec.Ecdsa.Secp256k1.verifyHashApi.artifact Arm.target {
    code := Impl.Ecdsa.Arm.Fn.verifySecp256k1 false
    verified := Proof.Ecdsa.Arm.Fn.verifySecp256k1 hasLaw.law false },
  Spec.Ecdsa.Secp256k1.verifyHashApi.artifact Arm.target {
    suffix := "_umaal"
    code := Impl.Ecdsa.Arm.Fn.verifySecp256k1 true
    verified := Proof.Ecdsa.Arm.Fn.verifySecp256k1 hasLaw.law true },
  Spec.Ecdsa.Rfc6979.Curves.secp256k1SignApi.artifact Arm.target {
    tables := [("hmac", Proof.HmacTable.Arm.tables Proof.HmacTable.Arm.vars)]
    code := Impl.Ecdsa.Arm.Fn.signSecp256k1 (Proof.HmacTable.Arm.fnsOf Proof.HmacTable.Arm.vars) false
    verified := Proof.Ecdsa.Arm.Fn.signSecp256k1 hasLaw.law false },
  Spec.Ecdsa.Rfc6979.Curves.secp256k1SignApi.artifact Arm.target {
    suffix := "_umaal"
    tables := [("hmac", Proof.HmacTable.Arm.tables Proof.HmacTable.Arm.vars)]
    code := Impl.Ecdsa.Arm.Fn.signSecp256k1 (Proof.HmacTable.Arm.fnsOf Proof.HmacTable.Arm.vars) true
    verified := Proof.Ecdsa.Arm.Fn.signSecp256k1 hasLaw.law true }]

spec_apis artifacts

end VG.Artifacts.EcdsaSecp256k1.Arm
