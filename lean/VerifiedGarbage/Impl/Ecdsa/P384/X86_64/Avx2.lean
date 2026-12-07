module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombAvx2

/-! # ECDSA over P-384 on x86-64 with AVX2: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- Where `vg_p384_mul_base_avx2` keeps the callee-saved registers: past `1 / R`, apart from its products' own space. -/
def mulBaseSavedP384Avx2 : List (Reg × Nat) := Cfg.saved.map fun (r, d) => (r, 6080 + d)

/-- `vg_p384_mul_base_avx2`: the comb in vectors, between saving the callee-saved registers and restoring them. -/
def mulBaseP384Avx2 : Prog isa :=
  .seq (.block (mulBaseSavedP384Avx2.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P384.Avx2.Comb.comb p384x.MP') <|
  .block (mulBaseSavedP384Avx2.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p384_mul_base_avx2`. -/
def callMulBaseP384Avx2 : Prog isa := .call "vg_p384_mul_base_avx2" mulBaseP384Avx2

/-- `vg_ecdsa_p384_sign_avx2`. -/
def signP384Avx2 : Prog isa := p384x.signBy callMulBaseP384Avx2

/-- `vg_p384_mul_base_avx2_noadx`: `mulBaseP384Avx2` with the baseline's products
(`p384`, without BMI2 and ADX). -/
def mulBaseP384Avx2NoAdx : Prog isa :=
  .seq (.block (mulBaseSavedP384Avx2.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P384.Avx2.Comb.comb p384.MP') <|
  .block (mulBaseSavedP384Avx2.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p384_mul_base_avx2_noadx`. -/
def callMulBaseP384Avx2NoAdx : Prog isa := .call "vg_p384_mul_base_avx2_noadx" mulBaseP384Avx2NoAdx

/-- `vg_ecdsa_p384_sign_avx2` without ADX: the baseline's with `[k]G` in vectors. -/
def signP384Avx2NoAdx : Prog isa := p384.signBy callMulBaseP384Avx2NoAdx

end VG.Impl.Ecdsa.X86_64
