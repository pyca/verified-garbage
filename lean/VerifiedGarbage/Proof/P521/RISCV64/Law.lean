module

public import VerifiedGarbage.Proof.Weierstrass.Law
public import VerifiedGarbage.Spec.P521
import VerifiedGarbage.Proof.P521.Curve
public import VerifiedGarbage.Proof.Ecdh.RISCV64.DivInv
import VerifiedGarbage.Proof.Weierstrass.InvArith
import VerifiedGarbage.Proof.Rsa.RISCV64.IbInverse
import VerifiedGarbage.Proof.Divstep.TcSBounds
import VerifiedGarbage.Proof.P521.Prime

/-! # P-521's group law and inversions, on RISCV64 -/

public section

namespace VG.Proof.P521.RISCV64

/-- P-521's group law, on RISCV64, which the proofs of the curve's functions on this
target take. Not exposed: its importers need only its type, not the algebra
of its proof. -/
def hasLaw : Proof.Weierstrass.HasLaw Spec.P521.curve := ⟨Proof.P521.law⟩

/-- What the inversion by divsteps modulo `p` needs (`Proof/Ecdh/RISCV64/DivInvWide.lean`): `p` is
prime, and the divsteps' law of RSA's key operations on RISCV64. -/
theorem divP : Proof.Ecdh.RISCV64.DivInv.DivOk Spec.P521.curve.p :=
  have hp : IsPrime Spec.P521.curve.p := Nat.prime_def.mp Proof.P521.curve_p_prime
  ⟨inferInstance, Proof.Weierstrass.invToM_of_prime hp, Proof.Ecdh.RISCV64.DivInv.gcd_of_isPrime hp⟩

/-- The same modulo `n`. -/
theorem divN : @Proof.Ecdh.RISCV64.DivInv.DivOk Spec.P521.curve.n ⟨by decide⟩ :=
  ⟨inferInstance, @Proof.Weierstrass.invToM_of_prime _ ⟨by decide⟩ Proof.P521.n_prime,
    Proof.Ecdh.RISCV64.DivInv.gcd_of_isPrime Proof.P521.n_prime⟩

end VG.Proof.P521.RISCV64
