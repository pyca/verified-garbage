module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvSpec
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvMain
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Spec.Secp256k1
import VerifiedGarbage.Proof.Secp256k1.Curve
import VerifiedGarbage.Proof.Secp256k1.Point
import VerifiedGarbage.Proof.Weierstrass.Cubic

/-! # secp256k1's group law and inversions, on PPC64LE -/

public section

namespace VG.Proof.Secp256k1.PPC64LE

/-- secp256k1's group law and inversions, on PPC64LE, which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.PPC64LE.HasLawInv Spec.Secp256k1.curve :=
  ⟨⟨Proof.Secp256k1.law⟩, fun hp => Proof.Weierstrass.PPC64LE.invSound_of_toM hp (Proof.Weierstrass.invToM_of_prime hp)⟩

end VG.Proof.Secp256k1.PPC64LE
