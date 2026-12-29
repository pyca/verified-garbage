module

public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
import VerifiedGarbage.Proof.EcKey.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.P256.HCombW
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
meta import VerifiedGarbage.Proof.EcKey.AArch64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint

/-! The comb that signing and public keys share is checked once, and their
literals read it. -/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64

-- The comb, which signing and public keys both call, is evaluated once.
materialize_code combBody
materialize_code comb
materialize_code sign
materialize_code publicKey

end VG.Impl.P256.HCombW
