module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedMatrix
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedSecrets
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRest

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64

/-- Whether two entries of the matrix are left after the groups of four
(ML-DSA-65), which some implementations sample as a pair. -/
def twoLeft (p : Spec.MlDsa.Params) : Bool := p.k * p.ℓ % 4 = 2

def prefixWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (two : Prog isa) (p : Spec.MlDsa.Params)
    (via : Bool := false) : Prog isa :=
  .seq (.block pro) (.seq (seedsWith c p (via && !twoLeft p)) (.seq (matrixWith c.pairedSha3 two P p via) (secretsWith c p via)))

def codeWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (two : Prog isa) (p : Spec.MlDsa.Params)
    (via : Bool := false) : Prog isa :=
  .seq (prefixWith c P two p via) (.seq (restWith c P p (via && !twoLeft p)) (.block epi))

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
