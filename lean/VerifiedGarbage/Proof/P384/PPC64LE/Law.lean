module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvSpec
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvMain
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Spec.P384
import VerifiedGarbage.Proof.P384.Curve
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Weierstrass.Cubic

/-! # P-384's group law and inversions, on PPC64LE -/

public section

namespace VG.Proof.P384.PPC64LE

/-- P-384's group law and inversions, on PPC64LE, which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.PPC64LE.HasLawInv Spec.P384.curve :=
  ⟨⟨Proof.P384.law⟩, fun hp => Proof.Weierstrass.PPC64LE.invSound_of_toM hp (Proof.Weierstrass.invToM_of_prime hp)⟩

end VG.Proof.P384.PPC64LE
