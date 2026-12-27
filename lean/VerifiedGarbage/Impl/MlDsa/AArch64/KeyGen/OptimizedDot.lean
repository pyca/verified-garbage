module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.KeyGen
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.DotInverse

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call

/-- The product of row `i`, once `r₀` rows' entries are gone from the space for `Â`. -/
def dotRow (p : Spec.MlDsa.Params) (r₀ i : Nat) : Prog isa :=
  callAt ("vg_mldsa_dot_inverse" ++ toString p.ℓ)
    (VG.Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ)
    [(.x0,.ptr (tP p)),(.x1,.ptr (wP p r₀ (p.ℓ*i))),(.x2,.ptr (sP 0)),(.x3,.ptr (sc oSS))]

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
