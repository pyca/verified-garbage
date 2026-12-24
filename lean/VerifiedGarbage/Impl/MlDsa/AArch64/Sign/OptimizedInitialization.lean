module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Spec.MlDsa

/-- The tables of `s₁` and `s₂`. -/
def secretTables (p : Params) : Prog isa := seqR (smallTableAt p) 0 ((p.ℓ + p.k + 1) / 2)

/-- `ρ″`. -/
def maskSeed (c : VG.Impl.Sha3.AArch64.Callee) : Prog isa :=
  shakeAtWith c [⟨.x25,32,32⟩,⟨.x26,oRND,32⟩,⟨.x27,0,64⟩] ⟨.x26,oMS,64⟩

end VG.Impl.MlDsa.AArch64.Sign
