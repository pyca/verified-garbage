module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86_64
public import VerifiedGarbage.Impl.Secp256k1.X86_64.Shared

/-! # secp256k1 on x86-64 -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

def publicKeySecp256k1 : Prog isa := Cfg.publicKey Ecdsa.X86_64.secp256k1

/-- `publicKeySecp256k1`, its repeated code shared. -/
def publicKeySecp256k1S : Prog isa := publicKeySecp256k1.shareSecp256k1 Impl.Secp256k1.X86_64.Shared.keyFns

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_secp256k1_public_key` as emitted: its code, then its cleanup. -/
def publicKeySecp256k1.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeySecp256k1S

/-- `publicKeySecp256k1.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeySecp256k1 : Prog isa := Impl.Frame.X86_64.framed publicKeySecp256k1.body

end VG.Impl.EcKey.X86_64.Fn
