module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window
public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6
public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6Z
public import VerifiedGarbage.Impl.P384.X86_64.Shared

/-! # ECDH over P-384 on x86-64 with AVX512_IFMA, and with AVX2 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- `p384x` without BMI2 and ADX (`Mod.adx`) in its scalar products: the AVX2 code
for CPUs that have AVX2 but not ADX. -/
def p384xNoAdx : Cfg := { p384x with adx := false }

/-- `p384x` inverting with `vg_inv6_ifma` (`Cfg.invIfma`): the AVX512_IFMA code. -/
def p384xi : Cfg := { p384x with invIfma := true }

/-- `[d]P` for P-384, with the loop in vectors, its scalar products those of `c`. -/
def mulQP384Vec (a : Impl.Fe48.X86_64.Vec) (f : String → Prog isa → Prog isa := fun _ c => c) (c : Cfg := p384x) : Prog isa :=
  .seq (.block (Cfg.maskK c)) <| .seq (Cfg.jwinPrepO c (2 * c.C.n)) <|
  .seq (Impl.Fe48.X86_64.P384.vwindow (Cfg.jwinCfgO c) (Cfg.invJAProg c) (2 * (c.R * c.R) % c.C.p) Impl.Fe48.X86_64.P384.rInv a f)
    (.block (Cfg.fixSign c))

/-- The six-base comb (`mulQP384C6`) as a function of its own, `vg_p384_comb6_ifma`, which ECDSA's verifier with
AVX512_IFMA shares. -/
def callComb6 (c : Cfg := p384xi) : Prog isa := .call "vg_p384_comb6_ifma" (mulQP384C6 c)

/-- `vg_ecdh_p384_ifma`, before its repeated code is shared: `[d]P` by the six-base comb (`callComb6`). -/
def exchangeP384Ifma : Prog isa := exchangeByP384 p384xi.divs (callComb6 p384xi.divs) (middleP384 p384xi)

/-- `exchangeP384Ifma`, its repeated code shared. -/
def exchangeP384IfmaS : Prog isa := exchangeP384Ifma.shareP384

/-- The six-base comb with 512-bit products in its plane's doublings (`P384C6Z.planeZ`), as a function of its own,
`vg_p384_comb6_zmm`, which ECDSA's verifier for Zen 5 shares. -/
def callComb6Z (c : Cfg := p384xi) : Prog isa := .call "vg_p384_comb6_zmm" (mulQP384C6G Impl.Fe48.X86_64.P384C6Z.planeZ c)

/-- `vg_ecdh_p384_ifma_zmm`, before its repeated code is shared: `exchangeP384Ifma` by `callComb6Z`. -/
def exchangeP384Zmm : Prog isa := exchangeByP384 p384xi.divs (callComb6Z p384xi.divs) (middleP384 p384xi)

/-- `exchangeP384Zmm`, its repeated code shared. -/
def exchangeP384ZmmS : Prog isa := exchangeP384Zmm.shareP384

/-- `vg_ecdh_p384_avx2` without ADX, before its repeated code is shared: its scalar products without BMI2 and ADX (`p384xNoAdx`). -/
def exchangeP384Avx2NoAdx : Prog isa :=
  exchangeByP384 p384xNoAdx.divs (mulQP384Vec .avx2 (Impl.Fe48.X86_64.P384.part .avx2) p384xNoAdx.divs) middleBaseP384

/-- `exchangeP384Avx2NoAdx`, its repeated code shared. -/
def exchangeP384Avx2NoAdxS : Prog isa := exchangeP384Avx2NoAdx.shareP384 "vg_ecdh_p384_avx2"

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p384_ifma` as emitted: its code, then its cleanup. -/
def exchangeP384Ifma.body : Prog isa := scrubAll .evex 32 40 _root_.VG.Impl.Ecdh.X86_64.exchangeP384IfmaS

/-- `exchangeP384Ifma.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP384Ifma : Prog isa := Impl.Frame.X86_64.goFramed exchangeP384Ifma.body

/-- `vg_ecdh_p384_ifma_zmm` as emitted: its code, then its cleanup. -/
def exchangeP384Zmm.body : Prog isa := scrubAll .evex 32 40 _root_.VG.Impl.Ecdh.X86_64.exchangeP384ZmmS

/-- `exchangeP384Zmm.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP384Zmm : Prog isa := Impl.Frame.X86_64.goFramed exchangeP384Zmm.body

/-- `exchangeP384Avx2NoAdx` as emitted: its code, then its cleanup. -/
def exchangeP384Avx2NoAdx.body : Prog isa := scrubAll .avx 32 24 _root_.VG.Impl.Ecdh.X86_64.exchangeP384Avx2NoAdxS

/-- `exchangeP384Avx2NoAdx.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP384Avx2NoAdx : Prog isa := Impl.Frame.X86_64.goFramed exchangeP384Avx2NoAdx.body

end VG.Impl.Ecdh.X86_64.Fn
