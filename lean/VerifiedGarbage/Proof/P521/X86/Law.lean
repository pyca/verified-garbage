module

public import VerifiedGarbage.Proof.Weierstrass.X86.InvInterface
import VerifiedGarbage.Proof.Weierstrass.X86.InvMain
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.P521.Curve
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.Weierstrass.Cubic

/-! # P-521's group law, on x86 (32-bit) -/

public section

namespace VG.Proof.P521.X86

/-- P-521's group law, on x86 (32-bit), which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.X86.Inv.HasLawInv Spec.P521.curve :=
  { law := Proof.P521.law
    inv := fun hp => Proof.Weierstrass.X86.Inv.invSound_of_toM hp (Proof.Weierstrass.invToM_of_prime hp) }

end VG.Proof.P521.X86
