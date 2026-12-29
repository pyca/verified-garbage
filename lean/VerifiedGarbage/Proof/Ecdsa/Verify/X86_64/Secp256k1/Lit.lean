module

public import VerifiedGarbage.Impl.Ecdsa.Verify.Secp256k1.X86_64
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Secp256k1Literals
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ecdsa.Verify.Secp256k1.X86_64
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.Secp256k1Literals
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.Secp256k1

open VG.Impl.Ecdsa.Verify.X86_64

materialize_code verifySecp256k1
materialize_code verifySecp256k1S

end VG.Proof.Ecdsa.Verify.X86_64.Secp256k1
