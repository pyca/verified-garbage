module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HCombAvx2

/-! # ECDSA over P-521 on x86-64 with AVX2: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- `vg_p521_mul_base_avx2_noadx`: the signed comb in vectors (`Fe48.X86_64.P521.Avx2.HComb`),
with the baseline's products (`p521s`, without BMI2 and ADX). -/
def mulBaseP521Avx2NoAdx : Prog isa :=
  .seq (.block (p521s.mulBaseSaved.map (fun p => .store { base := .rdi, disp := p.2 } p.1) ++ [.movqR .rsi .xmm10])) <|
  .seq (Impl.Fe48.X86_64.P521.Avx2.HComb.comb p521s.MP') <|
  .block (p521s.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p521_mul_base_avx2_noadx`. -/
def callMulBaseP521Avx2NoAdx : Prog isa := .call "vg_p521_mul_base_avx2_noadx" mulBaseP521Avx2NoAdx

/-- `vg_ecdsa_p521_sign_avx2` without ADX: the baseline's with `[k]G` in vectors. -/
def signP521Avx2NoAdx : Prog isa := p521s.divs.signP521By callMulBaseP521Avx2NoAdx

/-- `signP521Avx2NoAdx`, its repeated code shared. -/
def signP521Avx2NoAdxS : Prog isa := signP521Avx2NoAdx.shareP521

end VG.Impl.Ecdsa.X86_64
