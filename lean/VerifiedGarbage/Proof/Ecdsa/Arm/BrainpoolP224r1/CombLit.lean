module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
public import VerifiedGarbage.Proof.BrainpoolP224r1.Arm.CombLit
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
meta import VerifiedGarbage.Proof.BrainpoolP224r1.Arm.CombLit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-! Materialize brainpoolP224r1's signing, public-key and verification pipelines with the
comb for checked taint evaluation. -/

@[expose] public section
namespace VG
materialize_code Impl.Ecdsa.Arm.signBrainpoolP224r1Comb
materialize_code Impl.Ecdsa.Arm.publicKeyBrainpoolP224r1Comb
materialize_code Impl.Ecdsa.Arm.verifyBrainpoolP224r1Comb
materialize_code Impl.Ecdsa.Arm.signBrainpoolP224r1CombU
materialize_code Impl.Ecdsa.Arm.publicKeyBrainpoolP224r1CombU
materialize_code Impl.Ecdsa.Arm.verifyBrainpoolP224r1CombU
end VG
