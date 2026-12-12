module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWDbl
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWZtoh
public import VerifiedGarbage.Proof.Weierstrass.AArch64.FprogJ

/-! P-256's woven comb's field programs are a correct field compiler. -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Forward.HCombW

theorem cases : Cases
  | .madd => HCombWMadd.caseProof
  | .dbl => HCombWDbl.caseProof
  | .ztoh => HCombWZtoh.caseProof

theorem compiler_correct {size : Nat} (hsize : 8192≤size) :
    FieldCompilerCorrect VG.Impl.P256.HCombW.program size := by
  intro M base m _ Sl hL hAl hm ops V E s hi hS hLo hV
  exact field_ok cases hL hAl hm hsize ops hi hS hLo hV

end VG.Proof.Weierstrass.AArch64.Forward.HCombW
