module

-- separate module: the literals of the leaves of a subtree side by side, which only the cleanup's check evaluates

public import VerifiedGarbage.Impl.SlhDsa.X86_64.ForsSha2
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.ForsSha2
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHA2) on x86-64: the leaves of a subtree of FORS side by side, as literals

`Vec.fleaves` for each vector width, as literals (`materialize_code`), which
the check of what the cleanup needs of them (`ForsSha2Side.lean`) reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs

open VG.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2

def litAvx512 : Prog isa := avx512.fleaves
def litAvx2 : Prog isa := avx2.fleaves

materialize_code litAvx512
materialize_code litAvx2

end VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs
