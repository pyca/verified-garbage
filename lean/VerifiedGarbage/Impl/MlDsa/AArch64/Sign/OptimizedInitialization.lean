module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.OptimizedDecode
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Call
open VG.Spec.MlDsa

/-- The tables of `s₁` and `s₂`. -/
def secretTables (p : Params) : Prog isa :=
  .seq (seqR (fun r => smallTableAt p (.x25,skS1 p r) (s1P p r)) 0 p.ℓ)
    (seqR (fun i => smallTableAt p (.x25,skS2 p i) (s2P p i)) 0 p.k)

/-- `t̂₀`. -/
def decodeT0 (P : Prims) (p : Params) : Prog isa :=
  seqR (fun i => positiveDecode P (.x25,skT0 p i) 416 4095 4096 (5+3*p.k+3*p.ℓ+i)) 0 p.k

/-- `ρ″`. -/
def maskSeed (c : VG.Impl.Sha3.AArch64.Callee) : Prog isa :=
  shakeAtWith c [⟨.x25,32,32⟩,⟨.x26,oRND,32⟩,⟨.x27,0,64⟩] ⟨.x26,oMS,64⟩

end VG.Impl.MlDsa.AArch64.Sign
