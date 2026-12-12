module

public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.ArmComb
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Ecdsa.Secp256k1.ArmComb
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-! Materialize the shared signing and public-key pipelines for checked taint evaluation. -/

@[expose] public section
namespace VG
namespace Proof.Secp256k1.Arm.CombLit
materialize_code mulGFn := Impl.Weierstrass.Arm.mulGFnSecp256k1With false
materialize_code mulGFnU := Impl.Weierstrass.Arm.mulGFnSecp256k1With true
end Proof.Secp256k1.Arm.CombLit

/-- `vg_secp256k1_mul_g` (`_umaal`) has no frames. -/
theorem Impl.Weierstrass.Arm.mulGFnSecp256k1_noFrames (u : Bool) :
    (Impl.Weierstrass.Arm.mulGFnSecp256k1With u).noFrames = true := by
  cases u <;> lit_decide

materialize_code Impl.Ecdsa.Arm.signSecp256k1Comb
materialize_code Impl.Ecdsa.Arm.publicKeySecp256k1Comb
materialize_code Impl.Ecdsa.Arm.signSecp256k1CombU
materialize_code Impl.Ecdsa.Arm.publicKeySecp256k1CombU
end VG
