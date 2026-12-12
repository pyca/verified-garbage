module

public import VerifiedGarbage.Impl.Ecdsa.P256.ArmComb
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Impl.Ecdsa.P256.ArmComb
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-! Check the configured comb's instruction literal, and `vg_p256_mul_g`'s, once for subsequent audits. -/

@[expose] public section
namespace VG

namespace Proof.P256.Arm.CombLit
materialize_code mulGFn := Impl.Weierstrass.Arm.mulGFnP256With false
materialize_code mulGFnU := Impl.Weierstrass.Arm.mulGFnP256With true
end Proof.P256.Arm.CombLit

/-- `vg_p256_mul_g` (`_umaal`) has no frames. -/
theorem Impl.Weierstrass.Arm.mulGFnP256_noFrames (u : Bool) :
    (Impl.Weierstrass.Arm.mulGFnP256With u).noFrames = true := by
  cases u <;> lit_decide

materialize_code Impl.Weierstrass.Arm.mulGeneratorP256

end VG
