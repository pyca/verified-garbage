module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86
public import VerifiedGarbage.Impl.P521.HComb4Table

/-! # P-521's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb in four rounds of 19 combs:
their rows, then the top comb's scaled by `2`, `4` and `8`. -/
def p521d : CombData :=
  ⟨7, Impl.P521.hcomb4 ++ Impl.P521.hcomb4S, (0, 0), "VG_P521_COMB", false, true⟩

def p521Comb : Cfg := { p521 with comb := some p521d, hc4 := true }

/-- `vg_ecdsa_p521_sign_k`. -/
def signP521Comb : Prog isa := p521Comb.signComb

end VG.Impl.Ecdsa.X86
