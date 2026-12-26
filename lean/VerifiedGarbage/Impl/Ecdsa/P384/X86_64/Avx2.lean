module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4Avx2

/-! # ECDSA over P-384 on x86-64 with AVX2: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- P-384 with AVX2: the baseline (`p384s`), inverting with `vg_inv6_avx2`. -/
def p384sv : Cfg := { p384s with invAvx2 := true }

/-- Where `vg_p384_mul_base_avx2_noadx` keeps the callee-saved registers: past `1 / R`, apart from its products' own space. -/
def mulBaseSavedP384Avx2 : List (Reg × Nat) := Cfg.saved.map fun (r, d) => (r, 6080 + d)

/-- `vg_p384_mul_base_avx2_noadx`: the signed comb of `VG_P384_HCOMB64` (16 combs of 6 teeth in 4 rounds) in vectors
(`Fe48.X86_64.P384.Avx2.HComb4`), with the baseline's products (`p384sv`'s, `p384s`'s, without
BMI2 and ADX), then the results for the scalars its last addition fails for
(`hfixOne` of `Fe48.X86_64.P384.HComb.fix`). -/
def mulBaseP384Avx2NoAdx : Prog isa :=
  .seq (.block (mulBaseSavedP384Avx2.map (fun p => .store { base := .rdi, disp := p.2 } p.1) ++ [.movqR .rsi .xmm10])) <|
  .seq (Impl.Fe48.X86_64.P384.Avx2.HComb4.comb p384sv.MP') <|
  .block (Impl.Fe48.X86_64.P384.HComb.fix.flatMap p384sv.hfixOne ++
    mulBaseSavedP384Avx2.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p384_mul_base_avx2_noadx`. -/
def callMulBaseP384Avx2NoAdx : Prog isa := .call "vg_p384_mul_base_avx2_noadx" mulBaseP384Avx2NoAdx

/-- `vg_ecdsa_p384_sign_avx2` without ADX: the baseline's with `[k]G` in vectors, inverting with
`vg_inv6_avx2`. -/
def signP384Avx2NoAdx : Prog isa := p384sv.divs.signBy callMulBaseP384Avx2NoAdx

end VG.Impl.Ecdsa.X86_64
