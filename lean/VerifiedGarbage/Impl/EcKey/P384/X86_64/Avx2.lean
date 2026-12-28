module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.P384.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Avx2

/-! # P-384 public keys on x86-64 with AVX2: `[d]G` in vectors -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `vg_ec_p384_public_key_avx2` without ADX, before its repeated code is shared: the baseline's with `[d]G` in vectors. -/
def publicKeyP384Avx2NoAdx : Prog isa := publicKeyBaseP384 callMulBaseP384Avx2NoAdx

/-- `publicKeyP384Avx2NoAdx`, its repeated code shared. -/
def publicKeyP384Avx2NoAdxS : Prog isa := publicKeyP384Avx2NoAdx.shareP384 "vg_ec_p384_public_key"

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_p384_public_key_avx2` without ADX, as emitted: its code, then its cleanup. -/
def publicKeyP384Avx2NoAdx.body : Prog isa := scrubAll .avx 32 32 _root_.VG.Impl.EcKey.X86_64.publicKeyP384Avx2NoAdxS

/-- `publicKeyP384Avx2NoAdx.body` in a frame record of Go's shape (`Impl.Frame.X86_64.goFramed`). -/
def publicKeyP384Avx2NoAdx : Prog isa := Impl.Frame.X86_64.goFramed publicKeyP384Avx2NoAdx.body

end VG.Impl.EcKey.X86_64.Fn
