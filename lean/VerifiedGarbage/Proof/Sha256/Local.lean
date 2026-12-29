module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Sha256.Contract
import VerifiedGarbage.Proof.Sha256.Scratch
import VerifiedGarbage.Proof.Sha256.Digest
import VerifiedGarbage.Proof.MdStream.DigestScratch
meta import VerifiedGarbage.Proof.Framework.PostLocal
import VerifiedGarbage.Proof.Framework.PostLocal

/-!
# SHA-224 and SHA-256: the contracts read the memory only within the buffers
-/

public section

namespace VG.Proof.Sha256

open VG.Spec.Sha256

theorem update_local {M : ISA} (A : Abi M) :
    LocalContract A updateSig fun n => updateContract A n := by
  post_local (updatePost_local A.ptrBits) (updatePostOut_local A.ptrBits)

theorem finalize_local {M : ISA} (A : Abi M) :
    LocalContract A finalizeSig fun n => finalizeContract A n := by
  post_local (finalizePost_local A.ptrBits) (finalizePostOut_local A.ptrBits)

theorem finalize224_local {M : ISA} (A : Abi M) :
    LocalContract A finalize224Sig fun n => finalize224Contract A n := by
  post_local (finalize224Post_local A.ptrBits) (finalize224PostOut_local A.ptrBits)

theorem digest_local {M : ISA} (A : Abi M) (D : Nat) (digest : List Byte → List Byte) :
    LocalContract A (digestSig D) fun n => digestContract A D digest n := by
  post_local (MdStream.Digest.digestPost_local D digest A.ptrBits) (MdStream.Digest.digestPostOut_local D digest A.ptrBits)

end VG.Proof.Sha256
