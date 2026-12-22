module

public import VerifiedGarbage.Proof.Sha3.AArch64.Scalar.Backend
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Backend
public import VerifiedGarbage.Impl.Frame.AArch64.Frames

/-! # The implementations of `Keccak` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.Keccak.AArch64

def scalar : Proof.Sha3.AArch64.Permutation := Proof.Sha3.AArch64.Scalar.backend

-- FEAT_SHA3's Keccak is faster on Apple's cores, and slower on Neoverse N2.
def sha3 : Proof.Sha3.AArch64.Permutation :=
  { Proof.Sha3.AArch64.Sha3.Vector.backend with vendor := some "apple" }

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [sha3, scalar]

/-- FEAT_SHA3 for paired states, general registers for single ones. -/
def pairs : Proof.Sha3.AArch64.Permutation := Proof.Sha3.AArch64.Scalar.pairs

/-- The implementations for functions that permute paired states too. -/
def pairedVariants := [sha3, pairs, scalar]

/-! ## For Go's functions -/

/-- `sha3`, for Go's functions. -/
def sha3Go : Proof.Sha3.AArch64.Permutation :=
  { Proof.Sha3.AArch64.Sha3.Vector.backendGo with vendor := some "apple" }

/-- `variants`, for Go's functions. -/
def variantsGo := [sha3Go, Proof.Sha3.AArch64.Scalar.backendGo]

/-- `pairedVariants`, for Go's functions. -/
def pairedVariantsGo := [sha3Go, Proof.Sha3.AArch64.Scalar.pairsGo, Proof.Sha3.AArch64.Scalar.backendGo]

/-- `variants`, for functions that keep the frames `fr`. -/
def variantsFor : Impl.Frame.AArch64.Frames → List Proof.Sha3.AArch64.Permutation
  | .rust => variants
  | .go => variantsGo

/-- `pairedVariants`, for functions that keep the frames `fr`. -/
def pairedVariantsFor : Impl.Frame.AArch64.Frames → List Proof.Sha3.AArch64.Permutation
  | .rust => pairedVariants
  | .go => pairedVariantsGo

end VG.Proof.Variants.Keccak.AArch64
