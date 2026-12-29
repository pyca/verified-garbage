module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521Joint
meta import VerifiedGarbage.Impl.Fe58.AArch64.P521Joint
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# P-521 in 58-bit limbs: the code as literals

The kernel chooses the registers of this code when it evaluates it, which takes longer than checking the result. Each checked
part, and each function, is evaluated once here.
-/

@[expose] public section

namespace VG

open Impl.Fe58.AArch64.Hyb

materialize_value dblUV
materialize_value dblXg
materialize_value dblLL
materialize_value dblGG
materialize_value dblLD
materialize_value dblZN
materialize_value dblNN
materialize_code dblF
materialize_code finFn
materialize_value mulFc
materialize_code mulF
materialize_value startR
materialize_value entH
materialize_code maddF
materialize_code initH
materialize_code multH

end VG
