module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P192.X86_64
public import VerifiedGarbage.Impl.P192.X86_64.Shared

/-! # p192 on x86-64 -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

def publicKeyP192 : Prog isa := Cfg.publicKey Ecdsa.X86_64.p192

/-- `publicKeyP192`, its repeated code shared. -/
def publicKeyP192S : Prog isa := publicKeyP192.shareP192 Impl.P192.X86_64.Shared.keyFns

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p192_public_key` as emitted: its code, then its cleanup. -/
def publicKeyP192.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP192S

/-- `publicKeyP192.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeyP192 : Prog isa := Impl.Frame.X86_64.framed publicKeyP192.body

end VG.Impl.EcKey.X86_64.Fn
