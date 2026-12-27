module

public import VerifiedGarbage.Proof.Ffdh.Arm.ExchangeFinish
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Impl.Ffdh.Arm.Arithmetic
import VerifiedGarbage.Proof.Bignum.Arm.ArithmeticReady
import VerifiedGarbage.Proof.Ffdh.Arm.Octets
public import VerifiedGarbage.Proof.Ffdh.Arm.PrepareAt
import VerifiedGarbage.Proof.Ffdh.Arm.Range
import VerifiedGarbage.Proof.Bignum.Arm.KeepsLayout
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Ffdh.Arm.PrepareStack
public import VerifiedGarbage.Impl.Ffdh.Arm.Domain

/-! Native shared-secret exponentiation, range checking, export, and rejection masking. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt Operand)

def sharedValue (p : Inputs) (yb xb : List Byte) : Nat :=
  Spec.Rsa.powMod (Spec.Rsa.os2ip yb) (Spec.Rsa.os2ip xb) p.P

def sharedAccepted (p : Inputs) (yb xb : List Byte) : Bool :=
  decide (1 < sharedValue p yb xb ∧ sharedValue p yb xb < p.P - 1)

theorem Inputs.modulusBound (p : Inputs) : p.P < 2 ^ (8 * p.k) := by
  have bound := VG.Proof.Bignum.os2ip_lt (p.dom.take p.k)
  rw [p.pLength] at bound
  have convert : (256 : Nat) ^ p.k = 2 ^ (8 * p.k) := by rw [Nat.pow_mul]
  rw [convert] at bound
  exact bound

end VG.Proof.Ffdh.Arm
