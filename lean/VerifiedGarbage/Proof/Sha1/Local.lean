module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Sha1.Contract
import VerifiedGarbage.Proof.Sha1.Scratch
import VerifiedGarbage.Proof.MdStream.DigestScratch
meta import VerifiedGarbage.Proof.Framework.PostLocal
import VerifiedGarbage.Proof.Framework.PostLocal

/-!
# SHA-1: the contracts read the memory only within the buffers
-/

public section

namespace VG.Proof.Sha1

open VG.Spec.Sha1

theorem update_local {M : ISA} (A : Abi M) :
    LocalContract A updateSig fun n => updateContract A n := by
  post_local (updatePost_local A.ptrBits) (updatePostOut_local A.ptrBits)

theorem finalize_local {M : ISA} (A : Abi M) :
    LocalContract A finalizeSig fun n => finalizeContract A n := by
  post_local (finalizePost_local A.ptrBits) (finalizePostOut_local A.ptrBits)

theorem digest_local {M : ISA} (A : Abi M) :
    LocalContract A digestSig fun n => digestContract A n := by
  post_local (MdStream.Digest.digestPost_local 20 hash A.ptrBits) (MdStream.Digest.digestPostOut_local 20 hash A.ptrBits)

end VG.Proof.Sha1
