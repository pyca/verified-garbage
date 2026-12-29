module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP384r1.X86_64.Shared

/-! # brainpoolP384r1 on x86-64

Verification computes `[u]G` by the signature's signed comb (`Cfg.verifyGW`, from
`VG_BRAINPOOLP384R1_COMB`) and `[v]Q` by the window method for any `a` (`Cfg.mulVA`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64

def verifyBrainpoolP384r1 : Prog isa :=
  Cfg.verifyGW Ecdsa.X86_64.brainpoolp384r1SF
    (.seq (Ecdsa.X86_64.brainpoolp384r1SF.hPrepT Ecdsa.X86_64.brainpoolp384r1Comb 7 6 (Ecdsa.X86_64.brainpoolp384r1SF.sl U))
      Ecdsa.X86_64.brainpoolp384r1CombG)

/-- `verifyBrainpoolP384r1`, its repeated code shared. -/
def verifyBrainpoolP384r1S : Prog isa := verifyBrainpoolP384r1.shareBrainpoolP384r1

end VG.Impl.Ecdsa.Verify.X86_64
