module

public import VerifiedGarbage.Impl.Blake2.X86.CompressB
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Blake2.X86.CompressB
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86.Lit

/-!
# BLAKE2b on x86 (32-bit): the code as literals

The literal of the compression function (`materialize_code`) spares the
kernel building the instructions in every check that evaluates the code
(constant time, `spSafe`), and the streaming functions call it.
-/

@[expose] public section

namespace VG.Impl.Blake2.X86.CompressB

materialize_code compress

end VG.Impl.Blake2.X86.CompressB
