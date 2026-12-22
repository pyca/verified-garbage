module

public import VerifiedGarbage.Proof.Sha3.AArch64.X2Variant
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2

/-!
# Without a CPU feature, `vg_keccak_f1600_x2`.

The variant `VG.Variants.KeccakX2.AArch64.Scalar.variant`
(`Variants/KeccakX2/AArch64/Scalar.lean`), with the proofs its interface asks for.
-/

@[expose] public section

namespace VG.Proof.Variants.KeccakX2.AArch64.Scalar

def variant : Proof.Sha3.AArch64.X2Permutation where
  sha3 := .general
  suffix := ""
  features := []
  code := Impl.Sha3.AArch64.Neon.X2.code .general
  code_eq := rfl
  verified := Proof.Sha3.AArch64.Neon.X2.verified .general

/-- `variant`, for Go's functions: it saves no frame record of its own. -/
def variantGo : Proof.Sha3.AArch64.X2Permutation where
  sha3 := .generalGo
  suffix := ""
  features := []
  code := Impl.Sha3.AArch64.Neon.X2.code .generalGo
  code_eq := rfl
  verified := Proof.Sha3.AArch64.Neon.X2.verified .generalGo

end VG.Proof.Variants.KeccakX2.AArch64.Scalar
