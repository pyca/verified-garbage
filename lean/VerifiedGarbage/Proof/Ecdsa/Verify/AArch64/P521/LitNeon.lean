module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Literals
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P521.AArch64
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Literals
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ECDSA verification over P-521 on AArch64, its doublings in AdvSIMD: the code as a literal

As `Lit.lean` for `verifyP521`: the literal of `verifyP521Neon`, checked once here.
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdsa.Verify.AArch64.verifyP521Neon

end VG
