module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86
public import VerifiedGarbage.Impl.BrainpoolP512r1.HComb2Table

/-! # brainpoolP512r1's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSL`, six teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 42 rows of six teeth and the top comb's of 4 (`TCombCfg.combSL`). -/
def brainpoolp512r1d : CombData := ⟨6, Impl.BrainpoolP512r1.hcomb2, (0, 0), "VG_BRAINPOOLP512R1_COMB", false, true⟩

def brainpoolp512r1Comb : Cfg :=
  { brainpoolp512r1 with comb := some brainpoolp512r1d, short := some (42, 4), looped := true }

/-- `vg_ecdsa_brainpoolp512r1_sign_k`. -/
def signBrainpoolP512r1Comb : Prog isa := brainpoolp512r1Comb.signComb

end VG.Impl.Ecdsa.X86
