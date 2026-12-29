module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Impls
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSha2
public import VerifiedGarbage.Proof.SlhDsa.AArch64.WotsSha2CT
public import VerifiedGarbage.Proof.Variants.Sha256Compress.AArch64

/-! # The implementations of `SlhDsaSha2` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.SlhDsaSha2.AArch64

open VG.Proof.SlhDsa.AArch64

/-- FEAT_SHA256: SHA2's `thash4`, `wotsLeaves4` and the hashes of the message
with its instructions. -/
def sha2 : Sha2Impl where
  T := Thash4Sha2.sha2_16
  C := Proof.Variants.Sha256Compress.AArch64.sha2
  plain := by lit_decide
  W := WotsSha2.wotsImpl Sha2Scrub.sz rfl rfl Thash4Sha2.sha2_16 s!"vg_slhdsa_sha2_thash4_n16{Thash4Sha2.sha2_16.sfx}"
  wSide := ⟨by lit_decide, by lit_decide, by lit_decide⟩

/-- The baseline: SHA2's `thash4`, called for each step of `wotsLeaves4`, and
the hashes of the message with the compression function in general registers. -/
def scalar : Sha2Impl where
  T := Thash4Sha2.scalar16
  C := Proof.Variants.Sha256Compress.AArch64.scalar
  plain := by lit_decide
  W := .gen Sha2Scrub.sz Thash4Sha2.scalar16 s!"vg_slhdsa_sha2_thash4_n16{Thash4Sha2.scalar16.sfx}"
  wSide := KeyGen.wots_sideOf (.inr rfl) _ ⟨Thash4Sha2.scalar16.side, Thash4Sha2.scalar16.depth, Thash4Sha2.scalar16.plain⟩

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants : List Sha2Impl := [sha2, scalar]

end VG.Proof.Variants.SlhDsaSha2.AArch64
