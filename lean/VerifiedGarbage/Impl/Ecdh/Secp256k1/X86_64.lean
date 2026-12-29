module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86_64
public import VerifiedGarbage.Impl.Secp256k1.X86_64.Shared

/-! # secp256k1 on x86-64 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64

def exchangeSecp256k1 : Prog isa := Cfg.exchange Ecdsa.X86_64.secp256k1

/-- `exchangeSecp256k1`, its repeated code shared. -/
def exchangeSecp256k1S : Prog isa := exchangeSecp256k1.shareSecp256k1 []

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_secp256k1` as emitted: its code, then its cleanup. -/
def exchangeSecp256k1.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.Ecdh.X86_64.exchangeSecp256k1S

/-- `exchangeSecp256k1.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def exchangeSecp256k1 : Prog isa := Impl.Frame.X86_64.framed exchangeSecp256k1.body

end VG.Impl.Ecdh.X86_64.Fn
