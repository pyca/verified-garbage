module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86
public import VerifiedGarbage.Impl.BrainpoolP384r1.HCombTable

/-! # brainpoolP384r1's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb (two rounds of 28 combs). -/
def brainpoolp384r1d : CombData := ⟨7, Impl.BrainpoolP384r1.hcomb, (0, 0), "VG_BRAINPOOLP384R1_COMB", false, true⟩

def brainpoolp384r1Comb : Cfg := { brainpoolp384r1 with comb := some brainpoolp384r1d }

/-- `vg_ecdsa_brainpoolp384r1_sign_k`. -/
def signBrainpoolP384r1Comb : Prog isa := brainpoolp384r1Comb.signComb

end VG.Impl.Ecdsa.X86
