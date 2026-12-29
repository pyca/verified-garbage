module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP320r1.X86_64.Shared

/-! # brainpoolP320r1 on x86-64

Verification computes `[u]G` by the signature's signed comb (`Cfg.verifyGW`, from
`VG_BRAINPOOLP320R1_COMB`) and `[v]Q` by the window method for any `a` (`Cfg.mulVA`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64

def verifyBrainpoolP320r1 : Prog isa :=
  Cfg.verifyGW Ecdsa.X86_64.brainpoolp320r1SF
    (.seq (Ecdsa.X86_64.brainpoolp320r1SF.hPrepT Ecdsa.X86_64.brainpoolp320r1Comb 4 8 (Ecdsa.X86_64.brainpoolp320r1SF.sl U))
      Ecdsa.X86_64.brainpoolp320r1CombG)

/-- `verifyBrainpoolP320r1`, its repeated code shared. -/
def verifyBrainpoolP320r1S : Prog isa := verifyBrainpoolP320r1.shareBrainpoolP320r1

end VG.Impl.Ecdsa.Verify.X86_64
