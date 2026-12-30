module

public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdh.BrainpoolP384r1
import VerifiedGarbage.Impl.Ecdh.BrainpoolP384r1.ArmFn
import VerifiedGarbage.Proof.Ecdh.Arm.BrainpoolP384r1.Scrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.BrainpoolP384r1.Arm.Law
import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDH over brainpoolP384r1 (SP 800-56A) on ARMv7 -/

namespace VG.Artifacts.EcdhBrainpoolP384r1.Arm

open VG.Proof.BrainpoolP384r1.Arm (hasLaw)

public def artifacts : List (Artifact Arm.target) := [
  Spec.Ecdh.BrainpoolP384r1.exchangeApi.artifact Arm.target {
    code := Impl.Ecdh.Arm.Fn.exchangeBrainpoolP384r1 false
    verified := Proof.Ecdh.Arm.Fn.exchangeBrainpoolP384r1 hasLaw.law false },
  Spec.Ecdh.BrainpoolP384r1.exchangeApi.artifact Arm.target {
    suffix := "_umaal"
    code := Impl.Ecdh.Arm.Fn.exchangeBrainpoolP384r1 true
    verified := Proof.Ecdh.Arm.Fn.exchangeBrainpoolP384r1 hasLaw.law true }]

spec_apis artifacts

end VG.Artifacts.EcdhBrainpoolP384r1.Arm
