module

-- separate module: the literals of a signature's chains over a stub, which only the cleanup's check evaluates

public import VerifiedGarbage.Impl.SlhDsa.X86_64.VerifyChainsSha2
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.VerifyChainsSha2
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHA2) on x86-64: a signature's chains, as literals

Each implementation of the chains of a signature's verification for SHA2,
the one with `thash4` over an empty one, as literals (`materialize_code`),
which the check of what the cleanup needs of them (`VerifyChainsSha2Side.lean`)
reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyChainsSha2

open VG.X86_64
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2

def stub4 : Prog isa := Sha2.chains4 Spec.SlhDsa.sha2_128s "t" (.block [])
def litAvx512 : Prog isa := avx512.vchains
def litAvx2 : Prog isa := avx2.vchains

materialize_code stub4
materialize_code litAvx512
materialize_code litAvx2

end VG.Proof.SlhDsa.X86_64.VerifyChainsSha2
