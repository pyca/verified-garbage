module

-- separate module: the comb's literal, which `materialize_code` makes when the module is elaborated
public import VerifiedGarbage.Impl.Ed25519.RISCV64.Comb
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
meta import VerifiedGarbage.Impl.Ed25519.RISCV64.Comb
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.RISCV64.Inline
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit

/-! # The literal of the comb's function on RISC-V, for kernel-evaluated checks

`combRunBody` (`Impl/Ed25519/RISCV64/Comb.lean`), the body of `vg_ed25519_comb_run`, calls
nothing and writes no `ra`, so that it returns to where it was called from. -/

@[expose] public section

namespace VG

materialize_code Impl.Ed25519.RISCV64.combRunBody

end VG

namespace VG.Impl.Ed25519.RISCV64

open VG.RISCV64

theorem combRunBody_noCalls : combRunBody.noCalls = true := by lit_decide

theorem combRunBody_ra : combRunBody.allInstrs (fun i => dstOf i != some .ra) = true := by lit_decide

end VG.Impl.Ed25519.RISCV64
