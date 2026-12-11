module

public import VerifiedGarbage.Impl.Ecdsa.P192.X86
public import VerifiedGarbage.Impl.P192.HCombTable

/-! # P-192's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb (two rounds of fourteen combs). -/
def p192d : CombData := ⟨7, Impl.P192.hcomb, (0, 0), "VG_P192_COMB", false, true⟩

def p192Comb : Cfg := { p192 with comb := some p192d }

/-- `vg_ecdsa_p192_sign_k`. -/
def signP192Comb : Prog isa := p192Comb.signComb

end VG.Impl.Ecdsa.X86
