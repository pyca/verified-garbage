module

-- separate module: the literals' evaluation needs `meta` imports, which `Pass` does not want
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Impl.Scrub.X86_64
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
meta import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# The IFMA inversion's pass as a literal

No instruction of a pass of either shape writes `k3`, which holds the count of passes left.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-- The pass of eight limbs every third step. -/
def pass8 : List Instr := pass {}

/-- The pass of eleven limbs every second step. -/
def pass11 : List Instr := pass { L := 11, gap := 2 }

materialize_value pass8
materialize_value pass11

theorem pass8_keepsK : pass8.all (fun i => !(Impl.Scrub.X86_64.kWrites i).testBit 3) = true := by lit_decide

theorem pass11_keepsK : pass11.all (fun i => !(Impl.Scrub.X86_64.kWrites i).testBit 3) = true := by lit_decide

end VG.Proof.Weierstrass.X86_64.Inv52
