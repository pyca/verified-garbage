module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb.BrainpoolP224r1
public import VerifiedGarbage.Proof.Framework.RISCV64.Lit
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.BrainpoolP224r1Field.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb.BrainpoolP224r1
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Weierstrass.RISCV64.BrainpoolP224r1Field.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# `vg_brainpoolp224r1_mul_g` on RISC-V: the code as a literal

`vg_brainpoolp224r1_mul_g` as a literal (`materialize_code`), whose calls of the
field's functions refer to theirs, which its constant time and the absence
of frames its callers' calls need evaluate.
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdsa.RISCV64.Comb.mulGBrainpoolP224r1

/-- `vg_brainpoolp224r1_mul_g`'s code has no frame, which its callers' calls need. -/
theorem Impl.Ecdsa.RISCV64.Comb.mulGBrainpoolP224r1_noFrames : Impl.Ecdsa.RISCV64.Comb.mulGBrainpoolP224r1.noFrames = true := by
  lit_decide

end VG
