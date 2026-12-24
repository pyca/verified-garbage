module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.T0
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedHintFinish
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call

/-- The hints of row `i`, over `r₀[i]`: the windows' offsets are at `sc oPS`, and the table of `t₀[i]`
goes over the products. The code reads from 3 bytes before the packed `t₀[i]`. -/
def hintRow (p : Params) (i : Nat) : Prog isa :=
  callAt "vg_mldsa_hint_t0" VG.Impl.MlDsa.AArch64.Optimized.T0.hintT0
    [(.x0,.ptr (.x25,skT0 p i-3)),(.x1,.ptr (sc oPS)),(.x2,.ptr t1P),(.x3,.imm p.τ),(.x4,.imm p.γ₂),
      (.x5,.ptr (hP i)),(.x6,.ptr (wP p i))]

def hintStep (p : Params) (i : Nat) : Prog isa := .seq (hintRow p i) (.block hintFinish)

def hintVector (p : Params) : Prog isa := seqR (hintStep p) 0 p.k

end VG.Impl.MlDsa.AArch64.Sign.Optimized
