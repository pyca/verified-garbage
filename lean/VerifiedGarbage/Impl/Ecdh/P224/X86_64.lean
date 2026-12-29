module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
public import VerifiedGarbage.Impl.P224.X86_64.Shared

/-! # ECDH over P-224 on x86-64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64

/-- `vg_ecdh_p224`. -/
def exchangeP224 : Prog isa := Cfg.exchange Impl.Ecdsa.X86_64.p224

/-- `exchangeP224`, its repeated code shared. -/
def exchangeP224S : Prog isa := exchangeP224.shareP224

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_p224` as emitted: its code, then its cleanup. -/
def exchangeP224.body : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeP224S

/-- `exchangeP224.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def exchangeP224 : Prog isa := Impl.Frame.X86_64.framed exchangeP224.body

end VG.Impl.Ecdh.X86_64.Fn
