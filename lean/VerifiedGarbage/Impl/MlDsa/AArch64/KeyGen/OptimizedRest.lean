module

public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedNtt
public import VerifiedGarbage.Impl.MlDsa.AArch64.KeyGen.OptimizedRow

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.KeyGen.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call

/-- The batches `l`, the rows after each, and `shift`, from entry `e`, row `r` and block `d` of `pk`. -/
def batches (P : Prims) (p : Spec.MlDsa.Params) : List Batch → Nat → Nat → Nat → Prog isa
  | [], _, _, _ => .block []
  | b :: l, e, r, d => .seq (expB P p r e d b.kind) (.seq (seqR (row p r) r b.n)
      (.seq (shift p r b.n (e + b.kind.num)) (batches P p l (e + b.kind.num) (r + b.n) (d + b.kind.blocks))))

/-- The entries of `Â` that the batches `l` sample, and the rows that follow them. -/
def entries (l : List Batch) : Nat := (l.map (·.kind.num)).sum
def rowsOf (l : List Batch) : Nat := (l.map (·.n)).sum

def restWith (c : Impl.Sha3.AArch64.Callee) (P : Prims) (p : Spec.MlDsa.Params) : Prog isa :=
  .seq (.block copies) (.seq (seqR nttSecret 0 p.ℓ)
    (.seq (batches P p (plan p).first 0 0 0) (.seq (.block (trStart p))
      (.seq (batches P p (plan p).hash (entries (plan p).first) (rowsOf (plan p).first) 0)
        (.seq (.block (trMove p)) (trHashWith c p))))))

end VG.Impl.MlDsa.AArch64.KeyGen.Optimized
