module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86
public import VerifiedGarbage.Impl.BrainpoolP384r1.HComb2Table

/-! # brainpoolP384r1's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSF` -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 31 rows of six teeth and the top comb's of 6, as wide (`TCombCfg.combSF`). -/
def brainpoolp384r1d : CombData := ⟨6, Impl.BrainpoolP384r1.hcomb2, (0, 0), "VG_BRAINPOOLP384R1_COMB", false, true⟩

def brainpoolp384r1Comb : Cfg :=
  { brainpoolp384r1 with comb := some brainpoolp384r1d, short := some (31, 6), folded := true }

/-- `vg_ecdsa_brainpoolp384r1_sign_k`. -/
def signBrainpoolP384r1Comb : Prog isa := brainpoolp384r1Comb.signComb

end VG.Impl.Ecdsa.X86
