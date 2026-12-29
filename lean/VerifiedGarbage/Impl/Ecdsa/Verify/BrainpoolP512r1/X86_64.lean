module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP512r1.X86_64.Shared

/-! # brainpoolP512r1 on x86-64

Verification computes `[u]G` by the signature's signed comb (`Cfg.verifyGW`, from
`VG_BRAINPOOLP512R1_COMB`) and `[v]Q` by the window method for any `a` (`Cfg.mulVA`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64

def verifyBrainpoolP512r1 : Prog isa :=
  Cfg.verifyGW Ecdsa.X86_64.brainpoolp512r1SF
    (.seq (Ecdsa.X86_64.brainpoolp512r1SF.hPrepT Ecdsa.X86_64.brainpoolp512r1Comb 12 8 (Ecdsa.X86_64.brainpoolp512r1SF.sl U) 1)
      Ecdsa.X86_64.brainpoolp512r1CombG)

/-- `verifyBrainpoolP512r1`, its repeated code shared. -/
def verifyBrainpoolP512r1S : Prog isa := verifyBrainpoolP512r1.shareBrainpoolP512r1

end VG.Impl.Ecdsa.Verify.X86_64
