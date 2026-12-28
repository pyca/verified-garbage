module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Window
public import VerifiedGarbage.Impl.Fe48.X86_64.P521WindowAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6
public import VerifiedGarbage.Impl.P521.X86_64.Shared

/-! # ECDH over P-521 on x86-64 with AVX512_IFMA, and with AVX2 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- `p521x` without BMI2 and ADX (`Mod.adx`) in its scalar products: the AVX2 code
for CPUs that have AVX2 and BMI2 but not ADX. -/
def p521xNoAdx : Cfg := { p521x with adx := false }

/-- `p521x` inverting with `vg_inv9_ifma` (`Cfg.invIfma`): the AVX512_IFMA code. -/
def p521xi : Cfg := { p521x with invIfma := true }

/-- The window method for P-521, in vectors, its scalar products those of `c`. -/
def winP521 (a : Impl.Fe48.X86_64.Vec) (f : String → Prog isa → Prog isa := fun _ c => c) (c : Cfg := p521x) : Prog isa :=
  match a with
  | .ifma => Impl.Fe48.X86_64.P521.vwindow c.MP' c.pPow f
  | .avx2 => Impl.Fe48.X86_64.P521.Avx2.vwindow c.MP' c.pPow f

/-- `[d]P` for P-521, in vectors, its scalar products those of `c`. -/
def mulQP521Vec (a : Impl.Fe48.X86_64.Vec) (f : String → Prog isa → Prog isa := fun _ c => c) (c : Cfg := p521x) : Prog isa :=
  .seq (.block (Cfg.maskK c ++ oddScalar 9 c.C.n (c.sl K) Impl.Fe48.X86_64.P521.S1)) <|
  .seq (winP521 a f c) (.block (Cfg.fixSign c))

/-- `[d]P` for P-521 by the six-base comb (`Impl.Fe48.X86_64.P521C6.combWin`), its scalar products those of `c`:
the odd scalar at `KS`, the comb's multiple of `P` at `R`, then the sign. -/
def mulQP521Comb (c : Cfg := p521xi) : Prog isa :=
  .seq (.block (Cfg.maskK c ++ oddScalar 9 c.C.n (c.sl K) Impl.Fe48.X86_64.P521.S1)) <|
  .seq (Impl.Fe48.X86_64.P521C6.combWin c.MP') (.block (Cfg.fixSign c))

/-- The six-base comb (`mulQP521Comb`) as a function of its own, `vg_p521_comb6_ifma`, which ECDSA's verifier with
AVX512_IFMA shares. -/
def callComb521 (c : Cfg := p521xi) : Prog isa := .call "vg_p521_comb6_ifma" (mulQP521Comb c)

/-- `vg_ecdh_p521_ifma`, before its repeated code is shared: `[d]P` by the six-base comb (`callComb521`). -/
def exchangeP521Ifma : Prog isa := Cfg.exchangeWith p521xi.divs (callComb521 p521xi.divs)

/-- `exchangeP521Ifma`, its repeated code shared. -/
def exchangeP521IfmaS : Prog isa := exchangeP521Ifma.shareP521

/-- `vg_ecdh_p521_avx2` without ADX, before its repeated code is shared: its scalar products without BMI2 and ADX (`p521xNoAdx`). -/
def exchangeP521Avx2NoAdx : Prog isa := Cfg.exchangeWith p521xNoAdx.divs (mulQP521Vec .avx2 Impl.Fe48.X86_64.P521.Avx2.partNoAdx p521xNoAdx.divs)

/-- `exchangeP521Avx2NoAdx`, its repeated code shared. -/
def exchangeP521Avx2NoAdxS : Prog isa := exchangeP521Avx2NoAdx.shareP521

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p521_ifma` as emitted: its code, then its cleanup. -/
def exchangeP521Ifma.body : Prog isa := scrubAll .evex 32 24 _root_.VG.Impl.Ecdh.X86_64.exchangeP521IfmaS

/-- `exchangeP521Ifma.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP521Ifma : Prog isa := Impl.Frame.X86_64.goFramed exchangeP521Ifma.body

/-- `exchangeP521Avx2NoAdx` as emitted: its code, then its cleanup. -/
def exchangeP521Avx2NoAdx.body : Prog isa := scrubAll .avx 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP521Avx2NoAdxS

/-- `exchangeP521Avx2NoAdx.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP521Avx2NoAdx : Prog isa := Impl.Frame.X86_64.goFramed exchangeP521Avx2NoAdx.body

end VG.Impl.Ecdh.X86_64.Fn
