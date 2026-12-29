module

-- separate module: the literals of SHA2's `thash4`, which the checks of its implementations' records evaluate

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Thash4Sha2
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Compress2
public import VerifiedGarbage.Impl.Sha256.X86_64.Stream
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.Thash4Sha2
meta import VerifiedGarbage.Impl.SlhDsa.X86_64.Compress2
meta import VerifiedGarbage.Impl.Sha256.X86_64.Stream
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA on x86-64: the code of SHA2's `thash4`, as literals

The code of each implementation of SHA2's `thash4` (`Thash4Sha2Impls.lean`),
a definition of its own, as a literal (`materialize_code`), which the checks
of its records evaluate.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2Lit

open VG.X86_64
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.Thash4Sha2 (thash4 thash4x2 thash1)
open VG.Impl.Sha256.X86_64.Stream (Callee)

/-- With the scalar compression function, called once per lane. -/
def seqScalar : Prog isa := thash4 Callee.scalar.name Callee.scalar.code

materialize_code seqScalar

/-- With the SHA extensions, two lanes at a time. -/
def pairShaNi : Prog isa := thash4x2 Compress2.name Compress2.compress2

materialize_code pairShaNi

/-- `thash1` with the scalar compression function. -/
def oneScalar : Prog isa := thash1 Callee.scalar.name Callee.scalar.code

materialize_code oneScalar

/-- `thash1` with the compression function of the SHA extensions. -/
def oneShaNi : Prog isa := thash1 Callee.shani.name Callee.shani.code

materialize_code oneShaNi

end VG.Proof.SlhDsa.X86_64.Thash4Sha2Lit
