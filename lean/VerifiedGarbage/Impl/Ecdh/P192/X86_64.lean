module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P192.X86_64
public import VerifiedGarbage.Impl.P192.X86_64.Shared

/-! # p192 on x86-64 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64

def exchangeP192 : Prog isa := Cfg.exchange Ecdsa.X86_64.p192

/-- `exchangeP192`, its repeated code shared. -/
def exchangeP192S : Prog isa := exchangeP192.shareP192 []

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p192` as emitted: its code, then its cleanup. -/
def exchangeP192.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.Ecdh.X86_64.exchangeP192S

/-- `exchangeP192.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def exchangeP192 : Prog isa := Impl.Frame.X86_64.framed exchangeP192.body

end VG.Impl.Ecdh.X86_64.Fn
