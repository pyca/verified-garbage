module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.P521.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Ifma

/-! # P-521 public keys on x86-64 with AVX512_IFMA: `[d]G` in vectors -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `vg_ec_p521_public_key_ifma`, before its repeated code is shared. -/
def publicKeyP521Ifma : Prog isa := Cfg.publicKeyBy p521xs.divs callMulBaseP521Ifma middleP521x

/-- `publicKeyP521Ifma`, its repeated code shared. -/
def publicKeyP521IfmaS : Prog isa := publicKeyP521Ifma.shareP521

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p521_public_key_ifma` as emitted: its code, then its cleanup. -/
def publicKeyP521Ifma.body : Prog isa := scrubAll .evex 32 24 _root_.VG.Impl.EcKey.X86_64.publicKeyP521IfmaS

/-- `publicKeyP521Ifma.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def publicKeyP521Ifma : Prog isa := Impl.Frame.X86_64.goFramed publicKeyP521Ifma.body

end VG.Impl.EcKey.X86_64.Fn
