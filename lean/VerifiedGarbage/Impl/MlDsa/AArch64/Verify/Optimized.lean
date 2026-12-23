module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.MontDot
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.AddSub
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.W1

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Verify.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.KeyGen VG.Impl.MlDsa.AArch64.Call
open VG.Impl.MlDsa.AArch64.Optimized

def forward (a : Ptr) : Prog isa :=
  callAt "vg_mldsa_ntt_positive" Ntt.staticNtt [(.x0,.ptr a)]

def inverse (a : Ptr) : Prog isa :=
  callAt "vg_mldsa_montgomery_inv_ntt" Inverse.staticCode [(.x0,.ptr a)]

/-- `t̂ · NTT(-c) + Σₛ Â[r, s] ẑ[s]`, with `t̂`, then row `r` of `Â`, at `a`. -/
def dotAt (p : Params) (a : Ptr) : Prog isa :=
  callAt ("vg_mldsa_montgomery_dot"++toString (p.ℓ+1)) (MontDot.dot (p.ℓ+1))
    [(.x0,.ptr (wP p)),(.x1,.ptr a),(.x2,.ptr (nP p))]

def dot (p : Params) (r : Nat) : Prog isa := dotAt p (tP p r)

/-- `0` to `-c`'s polynomial. -/
def zeroN (p : Params) : Prog isa := .seq (.block [.movz .x .x0 0 0]) (mask (nP p))

def subtract (p : Params) : Prog isa :=
  callAt "vg_mldsa_sub" (AddSub.code true) [(.x0,.ptr (nP p)),(.x1,.ptr (cP p))]

/-- `NTT(-c)`. -/
def negC (p : Params) : Prog isa := .seq (zeroN p) (.seq (subtract p) (forward (nP p)))

def hintPack (p : Params) (r : Nat) : Prog isa :=
  callAt "vg_mldsa_usehint_pack" W1.useHintPack
    [(.x0,.ptr ((bP p).1,(bP p).2+w1Len p*r)),(.x1,.ptr (hP p r)),
      (.x2,.ptr (wP p)),(.x3,.imm p.γ₂)]

end VG.Impl.MlDsa.AArch64.Verify.Optimized
