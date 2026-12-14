module

public import VerifiedGarbage.Impl.Fe58.AArch64.P521Neon
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Impl.Fe58.AArch64.P521Neon
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# The P-521 NEON doubling's and mixed addition's pieces as literals

Untrusted: everything here is checked by Lean. The kernel evaluates the footprints of the scalar products and the
NEON code they are woven with, and of the doubling and the mixed addition between their saves and restores: their literals
(`materialize_code`, `Proof/Framework/Lit.lean`) are checked once here.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Neon

open VG.AArch64 VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Neon

materialize_code mulZ := (.block (mulC false .x0 (72 * 6)) : Prog isa)
materialize_code sqrR := (.block (sqrRest 8 10) : Prog isa)
materialize_code mulB := (.block (mulC false .x0 (72 * 5)) : Prog isa)
materialize_code mulR := (.block (mulRest 8 10) : Prog isa)
materialize_code dblNc := (.block dblNcode : Prog isa)
materialize_code mulV := (.block (mulC false .x0 (72 * 7)) : Prog isa)
materialize_code sqrX := (.block (sqrC true .x0 (72 * 4)) : Prog isa)
materialize_code mulR108 := (.block (mulRest 10 8) : Prog isa)
materialize_code mulR102 := (.block (mulRest 10 2) : Prog isa)
materialize_code maddNl := (.block maddNlast : Prog isa)
materialize_code maddNc := (maddNcode : Prog isa)

end VG.Proof.Fe58.AArch64.Neon
