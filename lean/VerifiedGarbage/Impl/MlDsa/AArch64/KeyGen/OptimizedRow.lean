module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedDot
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.RowPack

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call

/-- Row `i` of `t`, once `r₀` rows' entries are gone from the space for `Â`, and its encodings in `pk` and `sk`. -/
def row (p : Spec.MlDsa.Params) (r₀ i : Nat) : Prog isa :=
  .seq (dotRow p r₀ i) (callAt "vg_mldsa_row_pack" Impl.MlDsa.AArch64.Optimized.RowPack.code
    [(.x0,.ptr (tP p)),(.x1,.ptr (sP (p.ℓ+i))),(.x2,.ptr (.x25,32+320*i)),(.x3,.ptr (.x27,oT0 p+416*i))])

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
