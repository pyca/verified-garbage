module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Sha3.Instances
import VerifiedGarbage.Proof.Sha3.Instances
import VerifiedGarbage.Proof.Sha3.PostOut
meta import VerifiedGarbage.Proof.Framework.PostLocal
import VerifiedGarbage.Proof.Framework.PostLocal

/-!
# SHA-3: the contracts read the memory only within the buffers
-/

public section

namespace VG.Proof.Sha3

open VG.Spec.Sha3

theorem update_local {M : ISA} (A : Abi M) (rate : Nat) :
    LocalContract A updateSig fun n => updateContract A rate n := by
  post_local (PostOut.updatePost_local rate A.ptrBits) (PostOut.updatePost_out rate A.ptrBits)

theorem finalize_local {M : ISA} (A : Abi M) (H : HashFn) :
    LocalContract A (finalizeSig H.len) fun n => finalizeContract A H n := by
  post_local (Instances.finalizePost_local A.ptrBits H) (Instances.finalizePostOut_local A.ptrBits H)

theorem xofFinalize_local {M : ISA} (A : Abi M) (X : Xof) :
    LocalContract A xofFinalizeSig fun n => xofFinalizeContract A X n := by
  post_local (Instances.xofFinalizePost_local A.ptrBits X) (Instances.xofFinalizePostOut_local A.ptrBits X)

theorem xofSqueeze_local {M : ISA} (A : Abi M) (X : Xof) :
    LocalContract A xofSqueezeSig fun n => xofSqueezeContract A X n := by
  post_local (Instances.xofSqueezePost_local A.ptrBits X) (Instances.xofSqueezePostOut_local A.ptrBits X)

end VG.Proof.Sha3
