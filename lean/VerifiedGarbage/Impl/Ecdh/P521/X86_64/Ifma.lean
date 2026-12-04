module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window

/-! # ECDH over P-521 on x86-64 with AVX512_IFMA -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- `[d]P` for P-521, in vectors. -/
def mulQP521Ifma (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (Cfg.maskK p521x ++ oddScalar 9 p521x.C.n (p521x.sl K) Impl.Fe48.X86_64.P521.S1)) <|
  .seq (Impl.Fe48.X86_64.P521.vwindow p521x.MP' p521x.pPow f) (.block (Cfg.fixSign p521x))

/-- `vg_ecdh_p521_ifma`. -/
def exchangeP521Ifma : Prog isa := Cfg.exchangeWith p521x (mulQP521Ifma Impl.Fe48.X86_64.P521.part)

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p521_ifma` as emitted: its code, then its cleanup. -/
def exchangeP521Ifma : Prog isa := scrubAll .evex 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP521Ifma

end VG.Impl.Ecdh.X86_64.Fn
