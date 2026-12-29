module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.X86_64
public import VerifiedGarbage.Impl.BrainpoolP256r1.X86_64.Shared

/-! # brainpoolP256r1 on x86-64

Verification computes `[u]G` by the signature's signed comb (`Cfg.verifyGW`, from
`VG_BRAINPOOLP256R1_COMB`) and `[v]Q` by the window method for any `a` (`Cfg.mulVA`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64

def verifyBrainpoolP256r1 : Prog isa :=
  Cfg.verifyGW Ecdsa.X86_64.brainpoolp256r1SF
    (.seq (Ecdsa.X86_64.brainpoolp256r1SF.hPrepT Ecdsa.X86_64.brainpoolp256r1Comb 2 2 (Ecdsa.X86_64.brainpoolp256r1SF.sl U))
      Ecdsa.X86_64.brainpoolp256r1CombG)

/-- `verifyBrainpoolP256r1`, its repeated code shared. -/
def verifyBrainpoolP256r1S : Prog isa := verifyBrainpoolP256r1.shareBrainpoolP256r1

end VG.Impl.Ecdsa.Verify.X86_64
