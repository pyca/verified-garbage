module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.BrainpoolP224r1
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Comb
import VerifiedGarbage.Proof.Ecdsa.Verify.Arm.BrainpoolP224r1.Comb
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ecdsa.Arm.BrainpoolP224r1.Scrub
import VerifiedGarbage.Impl.Ecdsa.Arm.VerifyHash
import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmFn
import VerifiedGarbage.Proof.BrainpoolP224r1.Arm.Law
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.BrainpoolP224r1Comb
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA over brainpoolP224r1 (FIPS 186-5) on ARMv7 -/

namespace VG.Artifacts.EcdsaBrainpoolP224r1.Arm

open VG.Proof.BrainpoolP224r1.Arm (hasLaw)

public def artifacts : List (Artifact Arm.target) := [
  Spec.Ecdsa.BrainpoolP224r1.verifyHashApi.artifact Arm.target {
    code := Impl.Ecdsa.Arm.Fn.verifyBrainpoolP224r1 false
    verified := Proof.Ecdsa.Arm.Fn.verifyBrainpoolP224r1 hasLaw.law false },
  Spec.Ecdsa.BrainpoolP224r1.verifyHashApi.artifact Arm.target {
    suffix := "_umaal"
    code := Impl.Ecdsa.Arm.Fn.verifyBrainpoolP224r1 true
    verified := Proof.Ecdsa.Arm.Fn.verifyBrainpoolP224r1 hasLaw.law true },
  Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1SignApi.artifact Arm.target {
    tables := [("hmac", Proof.HmacTable.Arm.tables Proof.HmacTable.Arm.vars)]
    code := Impl.Ecdsa.Arm.Fn.signBrainpoolP224r1 (Proof.HmacTable.Arm.fnsOf Proof.HmacTable.Arm.vars) false
    verified := Proof.Ecdsa.Arm.Fn.signBrainpoolP224r1 hasLaw.law false },
  Spec.Ecdsa.Rfc6979.Curves.brainpoolp224r1SignApi.artifact Arm.target {
    suffix := "_umaal"
    tables := [("hmac", Proof.HmacTable.Arm.tables Proof.HmacTable.Arm.vars)]
    code := Impl.Ecdsa.Arm.Fn.signBrainpoolP224r1 (Proof.HmacTable.Arm.fnsOf Proof.HmacTable.Arm.vars) true
    verified := Proof.Ecdsa.Arm.Fn.signBrainpoolP224r1 hasLaw.law true }]

spec_apis artifacts

end VG.Artifacts.EcdsaBrainpoolP224r1.Arm
