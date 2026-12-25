module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvSpec
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvMain
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Spec.P256
import VerifiedGarbage.Proof.P256.Curve
import VerifiedGarbage.Proof.Framework.Pratt
import VerifiedGarbage.Proof.P256.Point
import VerifiedGarbage.Proof.P256.Prime
import VerifiedGarbage.Proof.Weierstrass.Cubic
import VerifiedGarbage.Proof.Weierstrass.Group
import VerifiedGarbage.Proof.Weierstrass.Complete

/-! # P-256's group law and inversions, on PPC64LE -/

public section

namespace VG.Proof.P256.PPC64LE

/-- P-256's group law and inversions, on PPC64LE, which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.PPC64LE.HasLawInv Spec.P256.curve :=
  ⟨⟨Proof.P256.law⟩, fun hp => Proof.Weierstrass.PPC64LE.invSound_of_toM hp (Proof.Weierstrass.invToM_of_prime hp)⟩

end VG.Proof.P256.PPC64LE
