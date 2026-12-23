module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4

/-! # ECDSA over P-384 on x86-64 with AVX512_IFMA: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- P-384 with AVX512_IFMA: `p384` with the signed comb of `p384h4`
(`VG_P384_HCOMB64`), multiplying with BMI2 and ADX. -/
def p384xs : Cfg := { p384 with comb := none, gtab := some p384h4.d, hcomb := some p384h4, adx := true, avx2 := true }

/-- `vg_p384_mul_base_ifma`: the signed comb of 16 combs of 6 teeth in 4 rounds in vectors
(`Fe48.X86_64.P384.HComb4`), then the results
for the scalars its last addition fails for (`hfixOne`), between saving
the callee-saved registers in `ACC`'s slot, and `out` in `rsi` (`Fe48.X86_64.vzOut`), and restoring them. -/
def mulBaseP384Ifma : Prog isa :=
  .seq (.block (p384xs.mulBaseSaved.map (fun p => .store { base := .rdi, disp := p.2 } p.1) ++ [.movqR .rsi .xmm10])) <|
  .seq (Impl.Fe48.X86_64.P384.HComb4.comb4 p384xs.MP') <|
  .block (Impl.Fe48.X86_64.P384.HComb.fix.flatMap p384xs.hfixOne ++
    p384xs.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p384_mul_base_ifma`. -/
def callMulBaseP384Ifma : Prog isa := .call "vg_p384_mul_base_ifma" mulBaseP384Ifma

/-- `vg_ecdsa_p384_sign_ifma`. -/
def signP384Ifma : Prog isa := p384xs.divs.signBy callMulBaseP384Ifma

end VG.Impl.Ecdsa.X86_64
