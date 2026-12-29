module

-- separate module: the literals of SHA2's signing and verification over a stub, which only the cleanup's checks evaluate

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2Lit
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
public import VerifiedGarbage.Proof.Sha256.X86_64.Stream.Md
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubVerifyLit
meta import VerifiedGarbage.Proof.Sha256.X86_64.Stream.Md
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHA2) on x86-64: signing and verification over a stub, as literals

Signing and verification of SLH-DSA-SHA2-128s over the stub
`KeyGenSha2.stubFns`, whose `thash4`, compression function and streaming
functions are empty, as literals (`materialize_code`), which the check of
what their cleanup needs (`stubSide`) reads; and SHA-256's streaming
`update` and `finalize` over an empty compression function, for each amount
of its scratch space, which the check of what the cleanup needs of them
(`stubCallee`) reads.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignTop

open VG.X86_64
open VG.Spec.SlhDsa

def stubS2_128s : Prog isa := Impl.SlhDsa.X86_64.Sha2.sign sha2_128s KeyGenSha2.stubFns

materialize_code stubS2_128s

/-- The other functions verification calls, with an empty `thash1` and the
chains called by the name of the stub's `wotsLeaves4`, which may use as much
of the stack. -/
def stubV2 : Impl.SlhDsa.X86_64.Verify.VFns := ⟨"fp", "xp", "t", .block [], .call "w" (.block [])⟩

def stubV2_128s : Prog isa := Impl.SlhDsa.X86_64.Sha2.verify sha2_128s KeyGenSha2.stubFns stubV2

materialize_code stubV2_128s

def stubU0 : Prog isa := Impl.MdStream.X86_64.update (Proof.Sha256.X86_64.Stream.paramsS 0) "c" (.block [])
def stubU112 : Prog isa := Impl.MdStream.X86_64.update (Proof.Sha256.X86_64.Stream.paramsS 112) "c" (.block [])
def stubU560 : Prog isa := Impl.MdStream.X86_64.update (Proof.Sha256.X86_64.Stream.paramsS 560) "c" (.block [])
def stubF0 : Prog isa := Impl.MdStream.X86_64.finalize (Proof.Sha256.X86_64.Stream.paramsS 0) "c" (.block [])
def stubF112 : Prog isa := Impl.MdStream.X86_64.finalize (Proof.Sha256.X86_64.Stream.paramsS 112) "c" (.block [])
def stubF560 : Prog isa := Impl.MdStream.X86_64.finalize (Proof.Sha256.X86_64.Stream.paramsS 560) "c" (.block [])

materialize_code stubU0
materialize_code stubU112
materialize_code stubU560
materialize_code stubF0
materialize_code stubF112
materialize_code stubF560

end VG.Proof.SlhDsa.X86_64.SignTop
