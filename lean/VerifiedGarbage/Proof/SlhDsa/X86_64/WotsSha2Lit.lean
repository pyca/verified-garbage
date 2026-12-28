module

-- separate module: the literals of `wotsLeaves4` over a stub, which only the cleanup's check evaluates

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsSha2
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsSha2
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHA2) on x86-64: `wotsLeaves4` over a stub, as literals

Each implementation of `wotsLeaves4` for SHA2 over an empty `thash4`, as
literals (`materialize_code`), which the check of what the cleanup needs of
them (`WotsSha2Side.lean`) reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG.X86_64
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2

def stubSeq : Prog isa := Wots.wotsLeaves4 ⟨16, 35⟩ "t" (.block [])
def stubAvx512 : Prog isa := avx512.wotsLeaves "t" (.block [])
def stubAvx2 : Prog isa := avx2.wotsLeaves "t" (.block [])

materialize_code stubSeq
materialize_code stubAvx512
materialize_code stubAvx2

end VG.Proof.SlhDsa.X86_64.WotsSha2
