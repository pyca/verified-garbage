module

-- separate module: the literals of every `thash4`, which its checks and its callers' evaluate

public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
public import VerifiedGarbage.Proof.Sha3.Arm.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4
meta import VerifiedGarbage.Proof.Sha3.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-! # SLH-DSA on ARMv7: the code of each SHAKE `thash4`, and of its absorption of short messages, as literals -/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Lit

open VG.Arm

materialize_code shake16 := Impl.SlhDsa.Arm.Thash4.thash4 16
materialize_code shake24 := Impl.SlhDsa.Arm.Thash4.thash4 24
materialize_code shake32 := Impl.SlhDsa.Arm.Thash4.thash4 32

/-! The blocks that absorb a message of `F`'s or `H`'s length straight into
the interleaved state, for each number of its lanes (`Thash4Absorb`). -/

materialize_code absorb8 := (.block (Impl.SlhDsa.Arm.Thash4.absorbIn 8) : Prog isa)
materialize_code absorb10 := (.block (Impl.SlhDsa.Arm.Thash4.absorbIn 10) : Prog isa)
materialize_code absorb12 := (.block (Impl.SlhDsa.Arm.Thash4.absorbIn 12) : Prog isa)
materialize_code absorb13 := (.block (Impl.SlhDsa.Arm.Thash4.absorbIn 13) : Prog isa)
materialize_code absorb16 := (.block (Impl.SlhDsa.Arm.Thash4.absorbIn 16) : Prog isa)

end VG.Proof.SlhDsa.Arm.Thash4Lit
