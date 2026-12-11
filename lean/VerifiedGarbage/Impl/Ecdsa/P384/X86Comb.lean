module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86
public import VerifiedGarbage.Impl.P384.HCombTable

/-! # P-384's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb (two rounds of 28 combs). -/
def p384d : CombData := ⟨7, Impl.P384.hcomb, (0, 0), "VG_P384_COMB", false, true⟩

def p384Comb : Cfg := { p384 with comb := some p384d }

/-- `vg_ecdsa_p384_sign_k`. -/
def signP384Comb : Prog isa := p384Comb.signComb

end VG.Impl.Ecdsa.X86
