module

public import VerifiedGarbage.Impl.Rc2.X86_64.Fn
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Rc2.X86_64.Fn
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! # `vg_rc2_cbc_init`'s code as a literal, for kernel-evaluated checks -/

@[expose] public section

namespace VG.Impl.Rc2.X86_64.Fn

materialize_code cbcInit.body

end VG.Impl.Rc2.X86_64.Fn
