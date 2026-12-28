module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.P384.X86_64.Shared

/-! # P-384 public keys on x86-64: six-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- The checks of `d` and `Z` and the result, the end of `Cfg.middle`, a call: they are the same for every P-384
public key. -/
def publicKeyFinishP384 : Prog isa :=
  .call "vg_ec_p384_public_key_finish" (.block (p384.checkRange (p384.sl D) ++ p384.checkNonzero (p384.sl RZ) ++ Cfg.finish p384))

/-- `Cfg.middle` with its end a call. -/
def middleP384 (c : VG.Impl.Ecdsa.X86_64.Cfg) : Prog isa :=
  progs [c.mulPK (c.sl XM) (c.sl RX) (c.sl ACC),
    c.mulPK (c.sl X) (c.sl XM) (c.sl ONE),
    c.mulPK (c.sl YM) (c.sl RY) (c.sl ACC),
    c.mulPK (c.sl Y) (c.sl YM) (c.sl ONE),
    publicKeyFinishP384]

/-- The baseline's public key with `[d]G` by `P`: what follows the inversion is a call, which the public keys
without BMI2 and ADX share. -/
def publicKeyBaseP384 (P : Prog isa) : Prog isa :=
  Cfg.publicKeyBy p384s.divs P (.call "vg_ec_p384_public_key_middle" (middleP384 p384s))

/-- `vg_ec_p384_public_key`, before its repeated code is shared. -/
def publicKeyP384 : Prog isa := publicKeyBaseP384 p384s.divs.gMulKC

/-- `publicKeyP384`, its repeated code shared. -/
def publicKeyP384S : Prog isa := publicKeyP384.shareP384 "vg_ec_p384_public_key"

/-- `vg_ec_p384_public_key_adx`. -/
def publicKeyP384Adx : Prog isa := Cfg.publicKey p384x.divs

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p384_public_key` as emitted: its code, then its cleanup. -/
def publicKeyP384.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP384S

/-- `publicKeyP384.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def publicKeyP384 : Prog isa := Impl.Frame.X86_64.goFramed publicKeyP384.body

/-- `vg_ec_p384_public_key_adx` as emitted: its code, then its cleanup. -/
def publicKeyP384Adx : Prog isa := scrubAll .avx 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyP384Adx

end VG.Impl.EcKey.X86_64.Fn
