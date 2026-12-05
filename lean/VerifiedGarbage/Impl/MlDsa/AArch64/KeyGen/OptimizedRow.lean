module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedDot
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.RowPack

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call

/-- Row `i` of `t`, and its encodings in `pk` and `sk`. -/
def row (p : Spec.MlDsa.Params) (i : Nat) : Prog isa :=
  .seq (dotRow p i) (callAt "vg_mldsa_row_pack" Impl.MlDsa.AArch64.Optimized.RowPack.code
    [(.x0,.ptr (tP p)),(.x1,.ptr (sP p (p.ℓ+i))),(.x2,.ptr (.x26,32+320*i)),(.x3,.ptr (.x27,oT0 p+416*i))])

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
