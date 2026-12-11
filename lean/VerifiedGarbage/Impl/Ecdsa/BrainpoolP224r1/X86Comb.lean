module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86
public import VerifiedGarbage.Impl.BrainpoolP224r1.CombTable7

/-! # brainpoolP224r1's seven-bit fixed-base comb on 32-bit x86 -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for the comb by complete additions. -/
def brainpoolp224r1d : CombData := ⟨7, Impl.BrainpoolP224r1.comb7, Impl.BrainpoolP224r1.comb7Start, "VG_BRAINPOOLP224R1_COMB", false, false⟩

def brainpoolp224r1Comb : Cfg := { brainpoolp224r1 with comb := some brainpoolp224r1d }

/-- `vg_ecdsa_brainpoolp224r1_sign_k`. -/
def signBrainpoolP224r1Comb : Prog isa := brainpoolp224r1Comb.signComb

end VG.Impl.Ecdsa.X86
