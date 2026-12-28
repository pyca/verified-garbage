module

import VerifiedGarbage.Proof.Weierstrass.X86_64.P521Literals
public import VerifiedGarbage.Impl.EcKey.P521.X86_64.Ifma
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.P521Literals
meta import VerifiedGarbage.Impl.EcKey.P521.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# P-521 public keys on x86-64 with AVX512_IFMA: the code as a literal

As `Lit.lean`, for the code whose comb is in vectors.
-/

@[expose] public section

namespace VG

materialize_code Impl.EcKey.X86_64.publicKeyP521Ifma
materialize_code Impl.EcKey.X86_64.publicKeyP521IfmaS

end VG
