module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Ecdsa.X86_64.HambTail
public import VerifiedGarbage.Impl.P521.HCombTable

/-! # ECDSA over P-521 on x86-64 with AVX512_IFMA: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- The signed comb's tables (`Impl/P521/HCombTable.lean`): 38 combs of 7 teeth, 2 bits apart, over `[(n + 1) / 2]G`,
in the static `VG_P521_HCOMB`. -/
def p521HComb : CombData := { w := 7, tbl := Impl.P521.hcomb, start := (0, 0), tsym := "VG_P521_HCOMB" }

/-- `p521x` with the signed comb's tables (`gtab`) in place of the 7-bit comb's, which only the other variants read. -/
def p521xh : Cfg := { p521x with comb := none, gtab := some p521HComb }

/-- Where the incomplete part leaves round 0's sum: three slots' room at `7232`, which the selection used. -/
def p521hU : Nat := 7232

/-- `vg_p521_mul_base_ifma`: the signed comb, its incomplete part in vectors and its complete end in Montgomery's form,
between saving the callee-saved registers in `ACC`'s slot and restoring them. -/
def mulBaseP521Ifma : Prog isa :=
  .seq (.block (p521xh.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P521.HComb.comb p521xh.MP' p521hU) <|
  .seq (p521xh.hTailI p521HComb (Impl.Fe48.X86_64.P521.Comb.KD + 8) p521hU) <|
  .block (p521xh.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p521_mul_base_ifma`. -/
def callMulBaseP521Ifma : Prog isa := .call "vg_p521_mul_base_ifma" mulBaseP521Ifma

/-- `vg_ecdsa_p521_sign_ifma`. -/
def signP521Ifma : Prog isa := p521xh.signP521By callMulBaseP521Ifma

end VG.Impl.Ecdsa.X86_64
