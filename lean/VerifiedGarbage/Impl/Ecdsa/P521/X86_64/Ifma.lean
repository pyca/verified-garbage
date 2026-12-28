module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb8

/-! # ECDSA over P-521 on x86-64 with AVX512_IFMA: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- P-521 with AVX512_IFMA: `p521s`, whose table is the signed comb's
(`VG_P521_HCOMB6`), multiplying with BMI2 and ADX, inverting with `vg_inv9_ifma`. -/
def p521xs : Cfg := { p521s with adx := true, avx2 := true, verifyShared := true, invIfma := true }

/-- `[k]G` by a signed comb in vectors, `comb`, between saving the
callee-saved registers in `ACC`'s slot and restoring them. -/
def mulBaseWith (comb : Prog isa) : Prog isa :=
  .seq (.block (p521xs.mulBaseSaved.map (fun p => .store { base := .rdi, disp := p.2 } p.1) ++ [.movqR .rsi .xmm10])) <|
  .seq comb <|
  .block (p521xs.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- `vg_p521_mul_base_ifma`: the comb of eight lanes, for secret scalars, in 24 KiB of working space. -/
def mulBaseP521Ifma : Prog isa := mulBaseWith (Impl.Fe48.X86_64.P521Comb8.combCode p521xs.MP')

/-- A call of `vg_p521_mul_base_ifma`. -/
def callMulBaseP521Ifma : Prog isa := .call "vg_p521_mul_base_ifma" mulBaseP521Ifma

/-- `vg_p521_mul_base_pub_ifma`: `[k]G` for a public scalar, by the comb of one lane (`combPub`), in 8 KiB. -/
def mulBasePubP521Ifma : Prog isa := mulBaseWith (Impl.Fe48.X86_64.P521.HComb.combPub p521xs.MP')

/-- A call of `vg_p521_mul_base_pub_ifma`. -/
def callMulBasePubP521Ifma : Prog isa := .call "vg_p521_mul_base_pub_ifma" mulBasePubP521Ifma

/-- `vg_ecdsa_p521_sign_ifma`. -/
def signP521Ifma : Prog isa := p521xs.divs.signP521By callMulBaseP521Ifma

/-- `signP521Ifma`, its repeated code shared. -/
def signP521IfmaS : Prog isa := signP521Ifma.shareP521

end VG.Impl.Ecdsa.X86_64
