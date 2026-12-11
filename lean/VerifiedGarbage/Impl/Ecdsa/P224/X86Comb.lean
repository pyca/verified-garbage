module

public import VerifiedGarbage.Impl.Ecdsa.P224.X86
public import VerifiedGarbage.Impl.P224.HCombTable

/-! # P-224's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb (two rounds of sixteen combs,
for `k mod n`). -/
def p224d : CombData := ⟨7, Impl.P224.hcomb, (0, 0), "VG_P224_COMB", false, true⟩

def p224Comb : Cfg := { p224 with comb := some p224d }

/-- `vg_ecdsa_p224_sign_k`. -/
def signP224Comb : Prog isa := p224Comb.signComb

end VG.Impl.Ecdsa.X86
