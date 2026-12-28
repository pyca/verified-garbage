module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.P384.X86_64.Shared
public import VerifiedGarbage.Impl.Weierstrass.X86_64.DoubleIn

/-! # ECDH over P-384 on x86-64: six-word field elements and scalars, by the
Jacobian window method with an affine table (`Cfg.exchangeJA`, P-384 having
prime order) with the doubling in place
(`Impl/Weierstrass/X86_64/DoubleIn.lean`), shared with ECDSA verification
as `vg_p384_double_in` and its ADX variant. -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- The checks of `d` and `Z` and the result, the end of `Cfg.middle`, a call: they are the same for every P-384
exchange. -/
def exchangeFinishP384 : Prog isa :=
  .call "vg_ecdh_p384_finish" (.block (p384.checkRange (p384.sl D) ++ p384.checkNonzero (p384.sl RZ) ++ Cfg.finish p384))

/-- `Cfg.middle` with its end a call. -/
def middleP384 (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  progs [opProg c.MP' (.mul (c.sl XM) (c.sl RX) (c.sl ACC)),
    opProg c.MP' (.mul (c.sl X) (c.sl XM) (c.sl ONE)),
    exchangeFinishP384]

/-- `Cfg.exchangeWith` with `middle` by `M`. -/
def exchangeByP384 (c : VG.Impl.Ecdsa.X86_64.Cfg) (mq M : Prog isa) : Prog isa :=
  .seq (.block Cfg.args) <| .seq (Cfg.prefixC c none) <| .seq (Cfg.peerC c) <| .seq (Cfg.check c) <|
  .seq mq <| .seq c.pPow M

/-- `vg_ecdh_p384_middle`: what follows the inversion, which the exchanges without BMI2 and ADX share. -/
def middleBaseP384 : Prog isa := .call "vg_ecdh_p384_middle" (middleP384 p384)

/-- `vg_ecdh_p384`, before its repeated code is shared. -/
def exchangeP384 : Prog isa :=
  exchangeByP384 p384.divs
    (Cfg.mulQJA p384.divs (fun p => .call "vg_p384_double_in" (doubleIn p384.MH p384.rcbSlots p))) middleBaseP384

/-- `exchangeP384`, its repeated code shared. -/
def exchangeP384S : Prog isa := exchangeP384.shareP384 "vg_ecdh_p384"

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p384` as emitted: its code, then its cleanup. -/
def exchangeP384.body : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP384S

/-- `exchangeP384.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def exchangeP384 : Prog isa := Impl.Frame.X86_64.goFramed exchangeP384.body

end VG.Impl.Ecdh.X86_64.Fn
