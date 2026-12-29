module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Sha512.Contract
import VerifiedGarbage.Proof.Sha512.Scratch
import VerifiedGarbage.Proof.Sha512.Digest
import VerifiedGarbage.Proof.MdStream.DigestScratch
meta import VerifiedGarbage.Proof.Framework.PostLocal
import VerifiedGarbage.Proof.Framework.PostLocal

/-!
# SHA-384 and SHA-512: the contracts read the memory only within the buffers
-/

public section

namespace VG.Proof.Sha512

open VG.Spec.Sha512

theorem update_local {M : ISA} (A : Abi M) :
    LocalContract A updateSig fun n => updateContract A n := by
  post_local (updatePost_local A.ptrBits) (updatePostOut_local A.ptrBits)

theorem finalize_local {M : ISA} (A : Abi M) :
    LocalContract A finalizeSig fun n => finalizeContract A n := by
  post_local (finalizePost_local A.ptrBits) (finalizePostOut_local A.ptrBits)

theorem finalizeDigest_local {M : ISA} (A : Abi M) (iv : HashValue) (D : Nat) (digest : List Byte → List Byte) :
    LocalContract A (finalizeDigestSig D) fun n => finalizeDigestContract A iv D digest n := by
  post_local (finalizeDigestPost_local iv D digest A.ptrBits) (finalizeDigestPostOut_local iv D digest A.ptrBits)

theorem digest_local {M : ISA} (A : Abi M) (D : Nat) (digest : List Byte → List Byte) :
    LocalContract A (digestSig D) fun n => digestContract A D digest n := by
  post_local (MdStream.Digest.digestPost_local D digest A.ptrBits) (MdStream.Digest.digestPostOut_local D digest A.ptrBits)

end VG.Proof.Sha512
