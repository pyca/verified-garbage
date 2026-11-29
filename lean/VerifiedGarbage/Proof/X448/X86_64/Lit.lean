module

public import VerifiedGarbage.Impl.X448.X86_64
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.X448.X86_64
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# X448 on x86-64: the code as a literal

Materializing the code once avoids rebuilding the unrolled arithmetic in each
kernel-evaluated check. The field operations are templates
(`materialize_template`), each evaluated once with its offsets free rather
than once for every product, sum and swap of the code.
-/

@[expose] public section

namespace VG.Proof.X448.X86_64.Lit
open VG.Impl.X448.X86_64

materialize_template mulT := mul
materialize_template sqrT := sqr
materialize_template a24T := Field.a24 baseline
materialize_template addT := add
materialize_template subT := sub
materialize_template cswapT := cswap

/- The ladder, which `x448` and `x448Base` both contain, checked once. -/
materialize_code ladderB := ladder baseline

/- The step of the inversion, which every call of it contains. -/
materialize_code sqnMulB := (sqnMulFn baseline : Prog X86_64.isa)

end VG.Proof.X448.X86_64.Lit

namespace VG

materialize_code Impl.X448.X86_64.x448
materialize_code Impl.X448.X86_64.x448Base

end VG
