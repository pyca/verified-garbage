module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.P521.X86_64.Shared

/-! # P-521 public keys on x86-64: nine-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

/-- `vg_ec_p521_public_key`, before its repeated code is shared. -/
def publicKeyP521 : Prog isa := Cfg.publicKey Impl.Ecdsa.X86_64.p521s.divs

/-- `publicKeyP521`, its repeated code shared. -/
def publicKeyP521S : Prog isa := publicKeyP521.shareP521

/-- `Cfg.middle`, as a function the variants that multiply with BMI2 and ADX share. -/
def middleP521x : Prog isa := .call ("vg_ec_p521_public_key_out" ++ "_adx") (Cfg.middle Impl.Ecdsa.X86_64.p521x)

/-- `vg_ec_p521_public_key_adx`. -/
def publicKeyP521Adx : Prog isa := Cfg.publicKeyBy Impl.Ecdsa.X86_64.p521x.divs Impl.Ecdsa.X86_64.p521x.gMulKC middleP521x

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p521_public_key` as emitted: its code, then its cleanup. -/
def publicKeyP521.body : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyP521S

/-- `publicKeyP521.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def publicKeyP521 : Prog isa := Impl.Frame.X86_64.goFramed publicKeyP521.body

/-- `vg_ec_p521_public_key_adx` as emitted: its code, then its cleanup. -/
def publicKeyP521Adx : Prog isa := scrubAll .avx 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyP521Adx

end VG.Impl.EcKey.X86_64.Fn
