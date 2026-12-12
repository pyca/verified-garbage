module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedSecrets
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRest

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64

def prefixWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Spec.MlDsa.Params) (via : Bool := false) : Prog isa :=
  .seq (.block enter) (.seq (.block pro) (.seq (seedsWith c p via) (.seq (expAll P p via) (secretsWith c p via))))

def codeWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Spec.MlDsa.Params) (via : Bool := false) : Prog isa :=
  .seq (prefixWith c P p via) (.seq (restWith c p via) (.block epi))

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
