module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedDot
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.RowPack

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call
variable (P : Prims)

def bitPackAt (f : Ptr) (a b : Nat) (out : Ptr) (len : Nat) : Prog isa :=
  callAt "vg_mldsa_bit_pack" P.bitPack
    [(.x0,.ptr f),(.x1,.imm a),(.x2,.imm b),(.x3,.ptr out),(.x4,.imm len)]

def packSecret (p : Spec.MlDsa.Params) (r : Nat) : Prog isa :=
  bitPackAt P (sP p r) p.η p.η (.x27,128+lenS p*r) (lenS p)

/-- Row `i` of `t`, and its encodings in `pk` and `sk`. -/
def row (p : Spec.MlDsa.Params) (i : Nat) : Prog isa :=
  .seq (dotRow p i) (callAt "vg_mldsa_row_pack" Impl.MlDsa.AArch64.Optimized.RowPack.code
    [(.x0,.ptr (tP p)),(.x1,.ptr (sP p (p.ℓ+i))),(.x2,.ptr (.x26,32+320*i)),(.x3,.ptr (.x27,oT0 p+416*i))])

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
