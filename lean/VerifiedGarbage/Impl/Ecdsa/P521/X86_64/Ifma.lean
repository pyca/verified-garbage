module

public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Comb

/-! # ECDSA over P-521 on x86-64 with AVX512_IFMA: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- `vg_p521_mul_base_ifma`: the comb in vectors, between saving the
callee-saved registers in `ACC`'s slot and restoring them. -/
def mulBaseP521Ifma : Prog isa :=
  .seq (.block (p521x.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P521.Comb.comb p521x.MP') <|
  .block (p521x.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p521_mul_base_ifma`. -/
def callMulBaseP521Ifma : Prog isa := .call "vg_p521_mul_base_ifma" mulBaseP521Ifma

/-- `vg_ecdsa_p521_sign_ifma`. -/
def signP521Ifma : Prog isa := p521x.signP521By callMulBaseP521Ifma

end VG.Impl.Ecdsa.X86_64
