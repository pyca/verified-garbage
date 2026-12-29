module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
public import VerifiedGarbage.Impl.P224.X86_64.Shared

/-! # P-224 public keys on x86-64: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

/-- `vg_ec_p224_public_key`. -/
def publicKeyP224 : Prog isa := Cfg.publicKey Impl.Ecdsa.X86_64.p224

/-- `publicKeyP224`, its repeated code shared. -/
def publicKeyP224S : Prog isa := publicKeyP224.shareP224

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p224_public_key` as emitted: its code, then its cleanup. -/
def publicKeyP224.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP224S

/-- `publicKeyP224.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeyP224 : Prog isa := Impl.Frame.X86_64.framed publicKeyP224.body

end VG.Impl.EcKey.X86_64.Fn
