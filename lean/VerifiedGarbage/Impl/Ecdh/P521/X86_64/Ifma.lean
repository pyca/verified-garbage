module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window
public import VerifiedGarbage.Impl.Fe48.X86_64.P521WindowAvx2

/-! # ECDH over P-521 on x86-64 with AVX512_IFMA, and with AVX2 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- The window method for P-521, in vectors. -/
def winP521 (a : Impl.Fe48.X86_64.Vec) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  match a with
  | .ifma => Impl.Fe48.X86_64.P521.vwindow p521x.MP' p521x.pPow f
  | .avx2 => Impl.Fe48.X86_64.P521.Avx2.vwindow p521x.MP' p521x.pPow f

/-- `[d]P` for P-521, in vectors. -/
def mulQP521Vec (a : Impl.Fe48.X86_64.Vec) (f : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  .seq (.block (Cfg.maskK p521x ++ oddScalar 9 p521x.C.n (p521x.sl K) Impl.Fe48.X86_64.P521.S1)) <|
  .seq (winP521 a f) (.block (Cfg.fixSign p521x))

/-- `vg_ecdh_p521_ifma`. -/
def exchangeP521Ifma : Prog isa := Cfg.exchangeWith p521x (mulQP521Vec .ifma Impl.Fe48.X86_64.P521.part)

/-- `vg_ecdh_p521_avx2`. -/
def exchangeP521Avx2 : Prog isa := Cfg.exchangeWith p521x (mulQP521Vec .avx2 Impl.Fe48.X86_64.P521.Avx2.part)

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p521_ifma` as emitted: its code, then its cleanup. -/
def exchangeP521Ifma : Prog isa := scrubAll .evex 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP521Ifma

/-- `vg_ecdh_p521_avx2` as emitted: its code, then its cleanup. -/
def exchangeP521Avx2 : Prog isa := scrubAll .avx 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP521Avx2

end VG.Impl.Ecdh.X86_64.Fn
