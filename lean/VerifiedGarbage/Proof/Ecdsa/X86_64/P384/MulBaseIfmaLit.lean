module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Ifma
import VerifiedGarbage.Proof.Fe48.X86_64.P384TreeLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Ifma
meta import VerifiedGarbage.Proof.Fe48.X86_64.P384TreeLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# `[k]G` on P-384 with AVX512_IFMA: the code as a literal

Signing, public keys and verification call it: the literals of their code read this one.
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdsa.X86_64.mulBaseP384Ifma

end VG
