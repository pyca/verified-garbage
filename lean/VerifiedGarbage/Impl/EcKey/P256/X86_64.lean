module

public import VerifiedGarbage.Impl.P256.X86_64.Shared
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P256.X86_64

/-! # P-256 public keys on x86-64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

/-- `vg_ec_p256_public_key`. -/
def publicKeyP256 : Prog isa := Cfg.publicKey Impl.Ecdsa.X86_64.p256

/-- `vg_ec_p256_public_key_adx`. -/
def publicKeyP256Adx : Prog isa := Cfg.publicKey Impl.Ecdsa.X86_64.p256x

/-- `publicKeyP256`, its repeated code shared. -/
def publicKeyP256S : Prog isa := publicKeyP256.shareP256

/-- `publicKeyP256Adx`, its repeated code shared. -/
def publicKeyP256AdxS : Prog isa := publicKeyP256Adx.shareP256

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p256_public_key` as emitted: its code, then its cleanup. -/
def publicKeyP256.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP256S

/-- `publicKeyP256.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeyP256 : Prog isa := Impl.Frame.X86_64.framed publicKeyP256.body

/-- `vg_ec_p256_public_key_adx` as emitted: its code, then its cleanup. -/
def publicKeyP256Adx.body : Prog isa := scrubAll .avx 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP256AdxS

/-- `publicKeyP256Adx.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeyP256Adx : Prog isa := Impl.Frame.X86_64.framed publicKeyP256Adx.body

end VG.Impl.EcKey.X86_64.Fn
