module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86
public import VerifiedGarbage.Impl.BrainpoolP320r1.HComb2Table

/-! # brainpoolP320r1's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSL`, six teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 26 rows of six teeth and the top comb's of 4 (`TCombCfg.combSL`). Its rows of
2560 bytes are selected from the counter's low byte (`rowR`). -/
def brainpoolp320r1d : CombData :=
  ⟨6, Impl.BrainpoolP320r1.hcomb2, (0, 0), "VG_BRAINPOOLP320R1_COMB", false, true⟩

def brainpoolp320r1Comb : Cfg :=
  { brainpoolp320r1 with comb := some brainpoolp320r1d, short := some (26, 4), rowR := true, looped := true }

/-- `vg_ecdsa_brainpoolp320r1_sign_k`. -/
def signBrainpoolP320r1Comb : Prog isa := brainpoolp320r1Comb.signComb

end VG.Impl.Ecdsa.X86
