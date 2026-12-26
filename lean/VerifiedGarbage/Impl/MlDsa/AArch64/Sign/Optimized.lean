module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.DotInverse
public import VerifiedGarbage.Impl.MlDsa.AArch64.PreparedKey.Copy

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.Optimized
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Spec.MlDsa

/-- Preserve the sampled mask and transform directly into its working slot.
The destination coefficients are signed representatives within ten q. -/
def maskFinish (p : Params) (r : Nat) : Prog isa :=
  callAt "vg_mldsa_ntt_lazy_from" VG.Impl.MlDsa.AArch64.Optimized.Ntt.outNtt
    [(.x0,.ptr (yhP p r)),(.x1,.ptr (yP p r))]

/-- Accumulate a complete matrix row, at `a`, before one compensated inverse. -/
def rowAt (p : Params) (i : Nat) (a : Ptr) : Prog isa :=
  callAt ("vg_mldsa_dot_inverse" ++ toString p.ℓ)
    (VG.Impl.MlDsa.AArch64.Optimized.DotInverse.staticCode p.ℓ)
    [(.x0,.ptr (wP p i)),(.x1,.ptr a),(.x2,.ptr (yhP p 0)),(.x3,.ptr (sc oPS))]

/-- `rowAt` of row `i` of `Â`: the key's, if it has the matrix, or the one sampled. -/
def rowW (p : Params) (i : Nat) : Prog isa :=
  .ite (.nonzero .x .x22) (rowAt p i (VG.Impl.MlDsa.AArch64.PreparedKey.rowP p i 1)) (rowAt p i (aP p i 0))

end VG.Impl.MlDsa.AArch64.Sign.Optimized
