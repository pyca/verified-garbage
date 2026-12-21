module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Impls
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSha2
public import VerifiedGarbage.Proof.Variants.Sha256Compress.AArch64

/-! # The implementations of `SlhDsaSha2` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.SlhDsaSha2.AArch64

open VG.Proof.SlhDsa.AArch64

/-- FEAT_SHA256: SHA2's `thash4` and the hashes of the message with its
compression function. -/
def sha2 : Sha2Impl := ⟨Thash4Sha2.sha2_16, Proof.Variants.Sha256Compress.AArch64.sha2, by lit_decide⟩

/-- The baseline: SHA2's `thash4` and the hashes of the message with the
compression function in general registers. -/
def scalar : Sha2Impl := ⟨Thash4Sha2.scalar16, Proof.Variants.Sha256Compress.AArch64.scalar, by lit_decide⟩

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants : List Sha2Impl := [sha2, scalar]

end VG.Proof.Variants.SlhDsaSha2.AArch64
