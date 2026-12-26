module

public import VerifiedGarbage.Impl.Sha3.X86_64.Lines
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Sha3.X86_64.Lines
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# Keccak-f[1600] on x86-64 with AVX-512, in lines, as a literal

The permutation's code (`Impl/Sha3/X86_64/Lines.lean`) as a literal
(`materialize_code`, `Proof/Framework/Lit.lean`), so that the kernel builds it
once for every check that evaluates it.
-/

@[expose] public section

namespace VG

materialize_code Impl.Sha3.X86_64.Lines.permute
materialize_code Impl.Sha3.X86_64.Lines.absorbBlocks

end VG
