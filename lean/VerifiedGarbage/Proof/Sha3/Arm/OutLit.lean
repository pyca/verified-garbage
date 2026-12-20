module

public import VerifiedGarbage.Impl.Sha3.Arm.Out
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Sha3.Arm.Out
meta import VerifiedGarbage.Proof.Sha3.RcLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.Arm.Lit

-- separate module: the literals that the checks of `Out` and the constant-time checks of its callers evaluate

/-!
# Keccak-f[1600] on ARMv7: the code of the single-block permutation, as literals

The code of `Impl/Sha3/Arm/Out.lean` as literals (`materialize_code`): the
blocks that `Proof/Sha3/Arm/Out.lean` checks by evaluation, and the
functions whose constant time it checks.
-/

@[expose] public section

namespace VG.Proof.Sha3.Arm

open VG.Arm

materialize_code enterRateCode := (.block Impl.Sha3.Arm.enterRate : Prog isa)
materialize_code rcStoresCode := (.block Impl.Sha3.Arm.rcStores : Prog isa)

materialize_code leaveOut2Code := (.block (Impl.Sha3.Arm.leaveOut 2) : Prog isa)
materialize_code leaveOut3Code := (.block (Impl.Sha3.Arm.leaveOut 3) : Prog isa)
materialize_code leaveOut4Code := (.block (Impl.Sha3.Arm.leaveOut 4) : Prog isa)

materialize_code rateOut2 := Impl.Sha3.Arm.permRateOut 2
materialize_code rateOut3 := Impl.Sha3.Arm.permRateOut 3
materialize_code rateOut4 := Impl.Sha3.Arm.permRateOut 4

materialize_code roundsOut2 := Impl.Sha3.Arm.permOut 2
materialize_code roundsOut3 := Impl.Sha3.Arm.permOut 3
materialize_code roundsOut4 := Impl.Sha3.Arm.permOut 4

end VG.Proof.Sha3.Arm
