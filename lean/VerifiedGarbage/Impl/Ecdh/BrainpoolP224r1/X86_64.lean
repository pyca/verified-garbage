module

public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86_64

/-! # brainpoolP224r1 on x86-64 -/

@[expose] public section

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64

def exchangeBrainpoolP224r1 : Prog isa :=
  (Cfg.exchange Ecdsa.X86_64.brainpoolp224r1F).outlineBut Ecdsa.X86_64.brainpoolp224r1Keep Ecdsa.X86_64.brainpoolp224r1Fns

end VG.Impl.Ecdh.X86_64

namespace VG.Impl.Ecdh.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ecdh_brainpoolp224r1` as emitted: its code, then its cleanup. -/
def exchangeBrainpoolP224r1 : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.Ecdh.X86_64.exchangeBrainpoolP224r1

end VG.Impl.Ecdh.X86_64.Fn
