module

public import VerifiedGarbage.Impl.Ffdh.Arm.Domain
public import VerifiedGarbage.Proof.Bignum.Arm.ArithmeticReady
public import VerifiedGarbage.Proof.Ffdh.Arm.PrepareAt
public import VerifiedGarbage.Proof.Ffdh.Arm.PrepareStack
import VerifiedGarbage.Proof.Bignum.Arm.KeepsLayout
import VerifiedGarbage.Proof.Bignum.Arm.SmallConst
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Ffdh.Arm.Branch
import VerifiedGarbage.Proof.Ffdh.Arm.Head
import VerifiedGarbage.Proof.Ffdh.Arm.ImportAt
import VerifiedGarbage.Proof.Ffdh.Arm.QTest
import VerifiedGarbage.Proof.Ffdh.Arm.Range
import VerifiedGarbage.Proof.Ffdh.Arm.Subgroup
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! ### `Ffdh.Arm.CheckPublicTail`, which this module and modules that import it used -/

section

/-! The optional subgroup check of an imported public value. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt)

 def publicTailFlag (p : Inputs) (y : Nat) : BitVec 32 :=
  if p.hasQ = true then (if Spec.Rsa.powMod y p.Q p.P = 1 then 1 else 0) else 1

end VG.Proof.Ffdh.Arm

end

end

/-! Complete native range and subgroup checks of an imported public value. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.Mont
open VG.Proof.Rsa.Mont (numAt Operand arrAt)

def publicFlag (p : Inputs) (y : Nat) : BitVec 32 :=
  if 1 < y ∧ y < p.P - 1 then publicTailFlag p y else 0

end VG.Proof.Ffdh.Arm

end

/-! The entire imported-public-value body, including invalid public moduli. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.Mont

def bodyWrites (p : Inputs) (s : State) : List Region :=
  [⟨State.addr p.base, 8 * p.len⟩, ⟨State.addr s.sp, 72⟩]

def checkedPublicFlag (p : Inputs) (y : Nat) : BitVec 32 :=
  if Spec.Rsa.modulusValid p.P p.k = true then publicFlag p y else 0

end VG.Proof.Ffdh.Arm
