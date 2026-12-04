module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Response

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call

/-- No rejection branch: every response polynomial contributes to x24. -/
def zR (p : Params) (r : Nat) : Prog isa :=
  .seq (sumWindowsAt p t1P (s1P p r))
    (.seq (callAt "vg_mldsa_signed_add_norm" VG.Impl.MlDsa.AArch64.Optimized.Response.addNorm
      [(.x0,.ptr (yP p r)),(.x1,.ptr t1P),(.x2,.imm (p.γ₁-p.β))]) (.block and24))

end VG.Impl.MlDsa.AArch64.Sign.Optimized
