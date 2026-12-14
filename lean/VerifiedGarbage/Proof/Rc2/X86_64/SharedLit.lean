module

public import VerifiedGarbage.Impl.Rc2.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.Merge
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Rc2.X86_64.Stream.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Rc2.X86_64.Shared
meta import VerifiedGarbage.Proof.Rc2.X86_64.Stream.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! # RC2's initialization calling its shared PITABLE look-up, as a literal, its inlined form, and how it is cut into blocks -/

@[expose] public section

namespace VG.Proof.Rc2.X86_64.Shared

open VG VG.X86_64 VG.Impl.Rc2.X86_64
open VG.Impl.Rc2.X86_64.Shared (piCall)

materialize_code initCode := Shared.init piCall
materialize_code initCut := Shared.init id

theorem init_merge : (Shared.init id).merge = Stream.init.merge := by kernel_rfl

theorem init_inlineAll : (Shared.init piCall).inlineAll = (Shared.init id).inlineAll := by kernel_rfl

end VG.Proof.Rc2.X86_64.Shared
