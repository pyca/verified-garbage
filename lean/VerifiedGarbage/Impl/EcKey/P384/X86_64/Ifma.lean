module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.P384.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Ifma

/-! # P-384 public keys on x86-64 with AVX512_IFMA: `[d]G` in vectors -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `vg_ec_p384_public_key_ifma`, before its repeated code is shared. -/
def publicKeyP384Ifma : Prog isa := Cfg.publicKeyBy p384xs.divs callMulBaseP384Ifma (middleP384 p384xs)

/-- `publicKeyP384Ifma`, its repeated code shared. -/
def publicKeyP384IfmaS : Prog isa := publicKeyP384Ifma.shareP384

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p384_public_key_ifma` as emitted: its code, then its cleanup. -/
def publicKeyP384Ifma.body : Prog isa := scrubAll .evex 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP384IfmaS

/-- `publicKeyP384Ifma.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def publicKeyP384Ifma : Prog isa := Impl.Frame.X86_64.goFramed publicKeyP384Ifma.body

end VG.Impl.EcKey.X86_64.Fn
