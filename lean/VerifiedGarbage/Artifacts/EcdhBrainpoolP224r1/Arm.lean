module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdh.BrainpoolP224r1
import VerifiedGarbage.Impl.Ecdh.BrainpoolP224r1.ArmFn
import VerifiedGarbage.Proof.Ecdh.Arm.BrainpoolP224r1.Scrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.BrainpoolP224r1.Arm.Law
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDH over brainpoolP224r1 (SP 800-56A) on ARMv7 -/

namespace VG.Artifacts.EcdhBrainpoolP224r1.Arm

open VG.Proof.BrainpoolP224r1.Arm (hasLaw)

public def artifacts : List (Artifact Arm.target) := [
  Spec.Ecdh.BrainpoolP224r1.exchangeApi.artifact Arm.target {
    code := Impl.Ecdh.Arm.Fn.exchangeBrainpoolP224r1 false
    verified := Proof.Ecdh.Arm.Fn.exchangeBrainpoolP224r1 hasLaw.law false },
  Spec.Ecdh.BrainpoolP224r1.exchangeApi.artifact Arm.target {
    suffix := "_umaal"
    code := Impl.Ecdh.Arm.Fn.exchangeBrainpoolP224r1 true
    verified := Proof.Ecdh.Arm.Fn.exchangeBrainpoolP224r1 hasLaw.law true }]

spec_apis artifacts

end VG.Artifacts.EcdhBrainpoolP224r1.Arm
