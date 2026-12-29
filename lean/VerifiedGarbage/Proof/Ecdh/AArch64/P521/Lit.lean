module

public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Literals
import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Literals
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ECDH over P-521 on AArch64: the code as a literal

The kernel evaluates the code for several facts about it (`Verified.lean`), so its generators are run and checked once here.
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdh.AArch64.exchangeP521

end VG
