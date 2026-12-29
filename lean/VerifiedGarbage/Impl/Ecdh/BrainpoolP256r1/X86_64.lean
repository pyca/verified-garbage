module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP256r1.X86_64.Shared

/-! # brainpoolP256r1 on x86-64 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64

def exchangeBrainpoolP256r1 : Prog isa :=
  Cfg.exchangeA Ecdsa.X86_64.brainpoolp256r1F

/-- `exchangeBrainpoolP256r1`, its repeated code shared. -/
def exchangeBrainpoolP256r1S : Prog isa := exchangeBrainpoolP256r1.shareBrainpoolP256r1

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_brainpoolp256r1` as emitted: its code, then its cleanup. -/
def exchangeBrainpoolP256r1.body : Prog isa := scrubAll .sse 32 24 _root_.VG.Impl.Ecdh.X86_64.exchangeBrainpoolP256r1S

/-- `exchangeBrainpoolP256r1.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def exchangeBrainpoolP256r1 : Prog isa := Impl.Frame.X86_64.framed exchangeBrainpoolP256r1.body

end VG.Impl.Ecdh.X86_64.Fn
