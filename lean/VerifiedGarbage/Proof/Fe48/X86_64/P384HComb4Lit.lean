module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

-- separate module: literals, which the passes' proof (P384Step4) reads and no other change to it should rebuild
/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's pieces as literals

The parts of a pass of the comb of four rounds (`P384HComb4.lean`), as
literals (`materialize_code`), for `lit_decide`'s check that none of them
writes `k7`, where the pass is.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.HComb4

set_option compiler.extract_closed false

materialize_code step4
materialize_code pre1
materialize_code tail
materialize_code set4

end VG.Impl.Fe48.X86_64.P384.HComb4
