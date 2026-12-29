module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP224r1.X86_64.Shared

/-! # brainpoolP224r1 on x86-64

Verification computes `[u]G` by the signature's signed comb (`Cfg.verifyGW`, from
`VG_BRAINPOOLP224R1_COMB`) and `[v]Q` by the window method for any `a` (`Cfg.mulVA`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64

def verifyBrainpoolP224r1 : Prog isa :=
  Cfg.verifyGW Ecdsa.X86_64.brainpoolp224r1SF
    (.seq (Ecdsa.X86_64.brainpoolp224r1SF.hPrepT Ecdsa.X86_64.brainpoolp224r1Comb 2 4 (Ecdsa.X86_64.brainpoolp224r1SF.sl U))
      Ecdsa.X86_64.brainpoolp224r1CombG)

/-- `verifyBrainpoolP224r1`, its repeated code shared. -/
def verifyBrainpoolP224r1S : Prog isa := verifyBrainpoolP224r1.shareBrainpoolP224r1

end VG.Impl.Ecdsa.Verify.X86_64
