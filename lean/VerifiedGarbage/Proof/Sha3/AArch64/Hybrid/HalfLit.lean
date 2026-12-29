module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.Half
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.Half
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-! # The literal of half of Keccak-f[1600] on two states beside all of it on a third -/

@[expose] public section

namespace VG.Impl.Sha3.AArch64.Hybrid.Half
materialize_code code
end VG.Impl.Sha3.AArch64.Hybrid.Half
