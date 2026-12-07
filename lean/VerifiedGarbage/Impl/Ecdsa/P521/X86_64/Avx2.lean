module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521CombAvx2

/-! # ECDSA over P-521 on x86-64 with AVX2: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- `vg_p521_mul_base_avx2`: the comb in vectors, between saving the
callee-saved registers in `ACC`'s slot and restoring them. -/
def mulBaseP521Avx2 : Prog isa :=
  .seq (.block (p521x.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P521.Avx2.Comb.comb p521x.MP') <|
  .block (p521x.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p521_mul_base_avx2`. -/
def callMulBaseP521Avx2 : Prog isa := .call "vg_p521_mul_base_avx2" mulBaseP521Avx2

/-- `vg_ecdsa_p521_sign_avx2`. -/
def signP521Avx2 : Prog isa := p521x.signP521By callMulBaseP521Avx2

/-- `vg_p521_mul_base_avx2_noadx`: `mulBaseP521Avx2` with the baseline's products
(`p521`, without BMI2 and ADX). -/
def mulBaseP521Avx2NoAdx : Prog isa :=
  .seq (.block (p521.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P521.Avx2.Comb.comb p521.MP') <|
  .block (p521.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p521_mul_base_avx2_noadx`. -/
def callMulBaseP521Avx2NoAdx : Prog isa := .call "vg_p521_mul_base_avx2_noadx" mulBaseP521Avx2NoAdx

/-- `vg_ecdsa_p521_sign_avx2` without ADX: the baseline's with `[k]G` in vectors. -/
def signP521Avx2NoAdx : Prog isa := p521.signP521By callMulBaseP521Avx2NoAdx

end VG.Impl.Ecdsa.X86_64
