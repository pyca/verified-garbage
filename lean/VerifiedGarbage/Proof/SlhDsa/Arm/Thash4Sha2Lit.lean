module

-- separate module: the literal of SHA2's `thash4`, which its checks and its callers' evaluate

public import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4Sha2
public import VerifiedGarbage.Proof.Sha256.Arm.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Thash4Sha2
meta import VerifiedGarbage.Proof.Sha256.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

/-! # SLH-DSA on ARMv7: the code of SHA2's `thash4` and of `midInit`, as literals -/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Thash4Sha2Lit

open VG.Arm

materialize_code sha2 := Impl.SlhDsa.Arm.Thash4Sha2.thash4

materialize_code mid := Impl.SlhDsa.Arm.Thash4Sha2.midInit

end VG.Proof.SlhDsa.Arm.Thash4Sha2Lit
