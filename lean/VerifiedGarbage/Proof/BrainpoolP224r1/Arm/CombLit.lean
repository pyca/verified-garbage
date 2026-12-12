module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-! Check the configured comb's instruction literal once for subsequent audits. -/

@[expose] public section
namespace VG

namespace Proof.BrainpoolP224r1.Arm.CombLit
materialize_code mulGFn := Impl.Weierstrass.Arm.mulGFnBrainpoolP224r1With false
materialize_code mulGFnU := Impl.Weierstrass.Arm.mulGFnBrainpoolP224r1With true
end Proof.BrainpoolP224r1.Arm.CombLit

/-- `vg_brainpoolp224r1_mul_g` (`_umaal`) has no frames. -/
theorem Impl.Weierstrass.Arm.mulGFnBrainpoolP224r1_noFrames (u : Bool) :
    (Impl.Weierstrass.Arm.mulGFnBrainpoolP224r1With u).noFrames = true := by
  cases u <;> lit_decide

materialize_code Impl.Weierstrass.Arm.mulGeneratorBrainpoolP224r1

end VG
