module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86
public import VerifiedGarbage.Impl.BrainpoolP224r1.HComb2Table

/-! # brainpoolP224r1's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSL` -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 18 rows of six teeth and the top comb's of 4 (`TCombCfg.combSL`). -/
def brainpoolp224r1d : CombData := ⟨6, Impl.BrainpoolP224r1.hcomb2, (0, 0), "VG_BRAINPOOLP224R1_COMB", false, true⟩

def brainpoolp224r1Comb : Cfg :=
  { brainpoolp224r1 with comb := some brainpoolp224r1d, short := some (18, 4), looped := true }

/-- `vg_ecdsa_brainpoolp224r1_sign_k`. -/
def signBrainpoolP224r1Comb : Prog isa := brainpoolp224r1Comb.signComb

end VG.Impl.Ecdsa.X86
