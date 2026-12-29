module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP224r1.X86_64.Shared

/-! # brainpoolP224r1 on x86-64 -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

/-- `vg_ec_brainpoolp224r1_public_key`: `[d]G` by the signature's signed comb (`brainpoolp224r1CombG`), from
the bits of `d + c₀` (`Cfg.hPrepT`), with its products in functions. -/
def publicKeyBrainpoolP224r1 : Prog isa :=
  Cfg.publicKeyBy Ecdsa.X86_64.brainpoolp224r1SF
    (.seq (Ecdsa.X86_64.brainpoolp224r1SF.hPrepT Ecdsa.X86_64.brainpoolp224r1Comb 2 4 (Ecdsa.X86_64.brainpoolp224r1SF.sl Ecdsa.X86_64.K))
      Ecdsa.X86_64.brainpoolp224r1CombG)
    (Cfg.middle Ecdsa.X86_64.brainpoolp224r1SF)


/-- `publicKeyBrainpoolP224r1`, its repeated code shared. -/
def publicKeyBrainpoolP224r1S : Prog isa := publicKeyBrainpoolP224r1.shareBrainpoolP224r1

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_brainpoolp224r1_public_key` as emitted: its code, then its cleanup. -/
def publicKeyBrainpoolP224r1.body : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyBrainpoolP224r1S

/-- `publicKeyBrainpoolP224r1.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeyBrainpoolP224r1 : Prog isa := Impl.Frame.X86_64.framed publicKeyBrainpoolP224r1.body

end VG.Impl.EcKey.X86_64.Fn
