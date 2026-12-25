module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvSpec
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.InvMain
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Spec.BrainpoolP384r1
import VerifiedGarbage.Proof.BrainpoolP384r1.Curve
import VerifiedGarbage.Proof.BrainpoolP384r1.Point
import VerifiedGarbage.Proof.Weierstrass.Cubic

/-! # brainpoolP384r1's group law and inversions, on PPC64LE -/

public section

namespace VG.Proof.BrainpoolP384r1.PPC64LE

/-- brainpoolP384r1's group law and inversions, on PPC64LE, which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.PPC64LE.HasLawInv Spec.BrainpoolP384r1.curve :=
  ⟨⟨Proof.BrainpoolP384r1.law⟩, fun hp => Proof.Weierstrass.PPC64LE.invSound_of_toM hp (Proof.Weierstrass.invToM_of_prime hp)⟩

end VG.Proof.BrainpoolP384r1.PPC64LE
