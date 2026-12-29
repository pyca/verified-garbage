module

-- separate module: the literal of SHA2's key generation over a stub, which only the cleanup's check evaluates

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHA2) on x86-64: key generation over a stub, as a literal

Key generation of SLH-DSA-SHA2-128s over the stub `stubFns`, whose `thash4`,
compression function and streaming functions are empty, as a literal (`materialize_code`), which
the check of what its cleanup needs (`stubSide`) reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.KeyGenSha2

open VG.X86_64
open VG.Spec.SlhDsa

/-- The functions key generation calls, with an empty `thash4` and
compression function, by names of the stub's own. -/
def stubFns : Impl.SlhDsa.X86_64.Sha2.Fns :=
  ⟨⟨"t", .block [], "w", .block [], "v", .block [], "l", "x", "f"⟩, "c", .block [], ⟨64, 96, 32, 32, 76, "i", .block [], "u", .block [], "z", .block []⟩⟩

def stub128s : Prog isa := Impl.SlhDsa.X86_64.Sha2.keyGen sha2_128s stubFns

materialize_code stub128s

end VG.Proof.SlhDsa.X86_64.KeyGenSha2
