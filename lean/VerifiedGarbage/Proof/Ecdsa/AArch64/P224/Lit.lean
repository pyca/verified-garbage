module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.P224Literals
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P224Madd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P224Literals
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P224Madd
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ECDSA over P-224 on AArch64: the code as a literal

The field arithmetic is unrolled, so the kernel would build the instructions
again in every check that evaluates the code (constant time, properties of
every instruction): the literal of the code (`materialize_code`,
`Proof/Framework/Lit.lean`) is checked once here instead. The comb's woven addition is the
optimizer's output, which `Forward.P224Madd` already has as a literal (`mixedP224.lit`): the
comb's literal reads it, rather than the kernel running the optimizer again.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

/-- The comb's woven addition's literal, the optimizer's (`Forward.P224Madd`). -/
noncomputable abbrev mixedP224.lit : List VG.AArch64.Instr := VG.Proof.Weierstrass.AArch64.Forward.P224Madd.rightCode.lit
theorem mixedP224.lit_eq : mixedP224 = mixedP224.lit := VG.Proof.Weierstrass.AArch64.Forward.P224Madd.optimized_lit

end VG.Impl.Ecdsa.AArch64

namespace VG

materialize_code Impl.Ecdsa.AArch64.windowP224
materialize_code Impl.Ecdsa.AArch64.projAddP224
materialize_code Impl.Ecdsa.AArch64.combP224
materialize_code Impl.Ecdsa.AArch64.signP224

end VG
