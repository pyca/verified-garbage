module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64

/-! # brainpoolP320r1 on x86-64 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64

def exchangeBrainpoolP320r1 : Prog isa :=
  Cfg.exchangeA Ecdsa.X86_64.brainpoolp320r1F

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_brainpoolp320r1` as emitted: its code, then its cleanup. -/
def exchangeBrainpoolP320r1 : Prog isa := Impl.Save.X86_64.withSave [.rbp] <| scrubAll .sse 32 24 _root_.VG.Impl.Ecdh.X86_64.exchangeBrainpoolP320r1

end VG.Impl.Ecdh.X86_64.Fn
