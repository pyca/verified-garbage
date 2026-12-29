module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Sm3.Contract
import VerifiedGarbage.Proof.Sm3.Scratch
meta import VerifiedGarbage.Proof.Framework.PostLocal
import VerifiedGarbage.Proof.Framework.PostLocal

/-!
# SM3: the contracts read the memory only within the buffers
-/

public section

namespace VG.Proof.Sm3

open VG.Spec.Sm3

theorem update_local {M : ISA} (A : Abi M) :
    LocalContract A updateSig fun n => updateContract A n := by
  post_local (updatePost_local A.ptrBits) (updatePostOut_local A.ptrBits)

theorem finalize_local {M : ISA} (A : Abi M) :
    LocalContract A finalizeSig fun n => finalizeContract A n := by
  post_local (finalizePost_local A.ptrBits) (finalizePostOut_local A.ptrBits)

end VG.Proof.Sm3
