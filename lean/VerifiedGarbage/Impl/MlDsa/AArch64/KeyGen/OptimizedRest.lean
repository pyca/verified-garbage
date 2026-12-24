module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedNtt
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRow

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call

/-- The batches `l` and the rows after each, from row `r` and block `d` of `pk`. -/
def batches (P : Prims) (p : Spec.MlDsa.Params) : List Batch → Nat → Nat → Prog isa
  | [], _, _ => .block []
  | b :: l, r, d => .seq (expA2 P p b.e d b.blocks)
      (.seq (seqR (row p) r b.rows) (batches P p l (r + b.rows) (d + b.blocks)))

def restWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  .seq (.block copies) (.seq (seqR (nttSecret p) 0 p.ℓ)
    (.seq (seqR (expA3 P p) 0 (plan p).triples) (.seq (seqR (row p) 0 (plan p).rows)
      (.seq (.block (trStart p)) (.seq (batches P p (plan p).batches (plan p).rows 0)
        (.seq (.block (trMove p)) (trHashWith c p)))))))

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
