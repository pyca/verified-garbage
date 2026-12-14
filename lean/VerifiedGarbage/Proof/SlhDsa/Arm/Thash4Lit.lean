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

/-! # SLH-DSA on ARMv7: the code of each SHAKE `thash4`, as literals -/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Lit

open VG.Arm

materialize_code shake16 := Impl.SlhDsa.Arm.Thash4.thash4 16
materialize_code shake24 := Impl.SlhDsa.Arm.Thash4.thash4 24
materialize_code shake32 := Impl.SlhDsa.Arm.Thash4.thash4 32

end VG.Proof.SlhDsa.Arm.Thash4Lit
