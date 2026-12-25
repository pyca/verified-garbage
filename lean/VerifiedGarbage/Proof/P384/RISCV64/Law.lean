module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Spec.P384
import VerifiedGarbage.Proof.P384.Curve
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Weierstrass.Cubic
public import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInv
import VerifiedGarbage.Proof.Weierstrass.InvArith
import VerifiedGarbage.Proof.Rsa.RISCV64.IbInverse
import VerifiedGarbage.Proof.Divstep.TcSBounds
import VerifiedGarbage.Proof.P384.Prime

/-! # P-384's group law and inversions, on RISCV64 -/

public section

namespace VG.Proof.P384.RISCV64

/-- P-384's group law, on RISCV64, which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.HasLaw Spec.P384.curve := ⟨Proof.P384.law⟩

/-- What the inversion by divsteps modulo `p` needs (`Proof/Ecdh/RISCV64/DivInv.lean`): `p` is prime, and
the divsteps' law of RSA's key operations on RISCV64. -/
theorem divP : Proof.Ecdh.RISCV64.DivInv.DivOk Spec.P384.curve.p :=
  have hp : IsPrime Spec.P384.curve.p := Nat.prime_def.mp Proof.P384.curve_p_prime
  ⟨inferInstance, Proof.Weierstrass.invToM_of_prime hp, Proof.Ecdh.RISCV64.DivInv.gcd_of_isPrime hp⟩

/-- The same modulo `n`. -/
theorem divN : @Proof.Ecdh.RISCV64.DivInv.DivOk Spec.P384.curve.n ⟨by decide⟩ :=
  ⟨inferInstance, @Proof.Weierstrass.invToM_of_prime _ ⟨by decide⟩ Proof.P384.n_prime,
    Proof.Ecdh.RISCV64.DivInv.gcd_of_isPrime Proof.P384.n_prime⟩

end VG.Proof.P384.RISCV64
