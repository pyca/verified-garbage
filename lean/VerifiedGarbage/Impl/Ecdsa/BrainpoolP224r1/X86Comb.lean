module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86
public import VerifiedGarbage.Impl.BrainpoolP224r1.HCombTable

/-! # brainpoolP224r1's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb (two rounds of sixteen combs,
for `k mod n`). -/
def brainpoolp224r1d : CombData := ⟨7, Impl.BrainpoolP224r1.hcomb, (0, 0), "VG_BRAINPOOLP224R1_COMB", false, true⟩

def brainpoolp224r1Comb : Cfg := { brainpoolp224r1 with comb := some brainpoolp224r1d }

/-- `vg_ecdsa_brainpoolp224r1_sign_k`. -/
def signBrainpoolP224r1Comb : Prog isa := brainpoolp224r1Comb.signComb

end VG.Impl.Ecdsa.X86
