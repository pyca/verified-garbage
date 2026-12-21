module

public import VerifiedGarbage.Proof.Variants.KeccakX2.AArch64.Scalar
public import VerifiedGarbage.Proof.Variants.KeccakX2.AArch64.Sha3
public import VerifiedGarbage.Impl.Frame.AArch64.Frames

/-! # The implementations of `KeccakX2` on AArch64 -/

@[expose] public section

namespace VG.Proof.Variants.KeccakX2.AArch64

def scalar : Proof.Sha3.AArch64.X2Permutation := Proof.Variants.KeccakX2.AArch64.Scalar.variant

def sha3 : Proof.Sha3.AArch64.X2Permutation := Proof.Variants.KeccakX2.AArch64.Sha3.variant

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [sha3, scalar]

/-- `scalar`, for Go's functions. -/
def scalarGo : Proof.Sha3.AArch64.X2Permutation := Proof.Variants.KeccakX2.AArch64.Scalar.variantGo

/-- `variants`, for Go's functions. -/
def variantsGo := [sha3, scalarGo]

/-- `variants`, for functions that keep the frames `fr`. -/
def variantsFor : Impl.Frame.AArch64.Frames → List Proof.Sha3.AArch64.X2Permutation
  | .rust => variants
  | .go => variantsGo

end VG.Proof.Variants.KeccakX2.AArch64
