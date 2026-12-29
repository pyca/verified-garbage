module

-- separate module: the literals of `wotsLeaves8` and `wotsLeaves4` over a stub, which only the cleanup's check evaluates

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsShake
import VerifiedGarbage.Proof.Sha3.RcLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Sha3.RcLit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsShake
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHAKE) on x86-64: `wotsLeaves8` and `wotsLeaves4` over a stub, as literals

`wotsLeaves8` and `wotsLeaves4` over an empty `thash4`, as literals (`materialize_code`), which
the check of what the cleanup needs of them (`WotsShakeSide.lean`) reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG.X86_64
open VG.Impl.SlhDsa.X86_64.WotsShake

def stub16 : Prog isa := wotsLeaves8 ⟨16, 35⟩ "t" (.block [])
def stub32 : Prog isa := wotsLeaves8 ⟨32, 67⟩ "t" (.block [])
def stubSeq16 : Prog isa := Impl.SlhDsa.X86_64.Wots.wotsLeaves4 ⟨16, 35⟩ "t" (.block [])
def stubSeq32 : Prog isa := Impl.SlhDsa.X86_64.Wots.wotsLeaves4 ⟨32, 67⟩ "t" (.block [])

materialize_code stub16
materialize_code stub32
materialize_code stubSeq16
materialize_code stubSeq32

end VG.Proof.SlhDsa.X86_64.WotsShake
