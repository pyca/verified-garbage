module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.EcKey.X86_64
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP512r1.X86_64.Shared

/-! # brainpoolP512r1 on x86-64 -/

@[expose] public section

namespace VG.Impl.EcKey.X86_64

open VG.X86_64

/-- `vg_ec_brainpoolp512r1_public_key`: `[d]G` by the signature's signed comb (`brainpoolp512r1CombG`), from
the bits of `d + c₀` (`Cfg.hPrepT`), with its products in functions. -/
def publicKeyBrainpoolP512r1 : Prog isa :=
  Cfg.publicKeyBy Ecdsa.X86_64.brainpoolp512r1SF
    (.seq (Ecdsa.X86_64.brainpoolp512r1SF.hPrepT Ecdsa.X86_64.brainpoolp512r1Comb 12 8 (Ecdsa.X86_64.brainpoolp512r1SF.sl Ecdsa.X86_64.K) 1)
      Ecdsa.X86_64.brainpoolp512r1CombG)
    (Cfg.middle Ecdsa.X86_64.brainpoolp512r1SF)

/-- `publicKeyBrainpoolP512r1`, its repeated code shared. -/
def publicKeyBrainpoolP512r1S : Prog isa := publicKeyBrainpoolP512r1.shareBrainpoolP512r1

end VG.Impl.EcKey.X86_64

namespace VG.Impl.EcKey.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_ec_brainpoolp512r1_public_key` as emitted: its code, then its cleanup. -/
def publicKeyBrainpoolP512r1.body : Prog isa := scrubAll .sse 32 16 _root_.VG.Impl.EcKey.X86_64.publicKeyBrainpoolP512r1S

/-- `publicKeyBrainpoolP512r1.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def publicKeyBrainpoolP512r1 : Prog isa := Impl.Frame.X86_64.framed publicKeyBrainpoolP512r1.body

end VG.Impl.EcKey.X86_64.Fn
