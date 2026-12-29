module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Blake2.Contract
import VerifiedGarbage.Proof.Blake2.Scratch
meta import VerifiedGarbage.Proof.Framework.PostLocal
import VerifiedGarbage.Proof.Framework.PostLocal

/-!
# BLAKE2: the contracts read the memory only within the buffers
-/

public section

namespace VG.Proof.Blake2

open VG.Spec.Blake2

theorem updateB_local {M : ISA} (A : Abi M) :
    LocalContract A updateBSig fun n => updateBContract A n := by
  post_local (updateBPost_local A.ptrBits) (updateBPost_out A.ptrBits)

theorem finalizeB_local {M : ISA} (A : Abi M) :
    LocalContract A finalizeBSig fun n => finalizeBContract A n := by
  post_local (finalizeBPost_local A.ptrBits) (finalizeBPost_out A.ptrBits)

theorem updateS_local {M : ISA} (A : Abi M) :
    LocalContract A updateSSig fun n => updateSContract A n := by
  post_local (updateSPost_local A.ptrBits) (updateSPost_out A.ptrBits)

theorem finalizeS_local {M : ISA} (A : Abi M) :
    LocalContract A finalizeSSig fun n => finalizeSContract A n := by
  post_local (finalizeSPost_local A.ptrBits) (finalizeSPost_out A.ptrBits)

end VG.Proof.Blake2
