module

-- separate module: the literals of `leaves` over a stub, which only the cleanup's check evaluates

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fors
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.Fors
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA on x86-64: the leaves of a subtree of FORS over a stub, as literals

`Fors.leaves` over an empty `thash4`, as literals (`materialize_code`), which
the check of what the cleanup needs of them (`ForsLeavesSide.lean`) reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Fors

open VG.X86_64

def stub128s : Prog isa := Impl.SlhDsa.X86_64.Fors.leaves ⟨16, 35⟩ 12 "t" (.block [])
def stub128f : Prog isa := Impl.SlhDsa.X86_64.Fors.leaves ⟨16, 35⟩ 6 "t" (.block [])
def stub256s : Prog isa := Impl.SlhDsa.X86_64.Fors.leaves ⟨32, 67⟩ 14 "t" (.block [])

materialize_code stub128s
materialize_code stub128f
materialize_code stub256s

end VG.Proof.SlhDsa.X86_64.Fors
