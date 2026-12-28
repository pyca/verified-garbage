module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.P521.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Avx2

/-! # P-521 public keys on x86-64 with AVX2: `[d]G` in vectors -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `vg_ec_p521_public_key_avx2` without ADX, before its repeated code is shared: the baseline's with `[d]G` in vectors. -/
def publicKeyP521Avx2NoAdx : Prog isa := Cfg.publicKeyBy p521s.divs callMulBaseP521Avx2NoAdx (Cfg.middle p521s)

/-- `publicKeyP521Avx2NoAdx`, its repeated code shared. -/
def publicKeyP521Avx2NoAdxS : Prog isa := publicKeyP521Avx2NoAdx.shareP521

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p521_public_key_avx2` without ADX, as emitted: its code, then its cleanup. -/
def publicKeyP521Avx2NoAdx.body : Prog isa := scrubAll .avx 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyP521Avx2NoAdxS

/-- `publicKeyP521Avx2NoAdx.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def publicKeyP521Avx2NoAdx : Prog isa := Impl.Frame.X86_64.goFramed publicKeyP521Avx2NoAdx.body

end VG.Impl.EcKey.X86_64.Fn
