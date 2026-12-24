module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedSecrets
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRest

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64

/-- The seeds, `s₁ ‖ s₂`, and `ρ` in the seeds of the samplers of `Â`. -/
def prefixWith (c : Impl.Sha3.AArch64.Callee) (p : Spec.MlDsa.Params) : Prog isa :=
  .seq (.block enter) (.seq (.block pro) (.seq (seedsWith c p) (.seq (secretsWith c p)
    (.block ((List.range 3).flatMap copySeed)))))

def codeWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  .seq (prefixWith c p) (.seq (restWith c P p) (.block epi))

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
