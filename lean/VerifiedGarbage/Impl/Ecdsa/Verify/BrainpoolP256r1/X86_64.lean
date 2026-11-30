module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.CombGeneral
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.X86_64

/-! # brainpoolP256r1 on x86-64

Verification computes `[u]G` by the signature's comb (`Cfg.verifyG`, from
`VG_BRAINPOOLP256R1_COMB`) and `[v]Q` by the ladder. -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64

open VG.X86_64

def verifyBrainpoolP256r1 : Prog isa :=
  (Cfg.verifyGW Ecdsa.X86_64.brainpoolp256r1SF Ecdsa.X86_64.brainpoolp256r1CombG).outlineBut Ecdsa.X86_64.brainpoolp256r1Keep Ecdsa.X86_64.brainpoolp256r1Fns

end VG.Impl.Ecdsa.Verify.X86_64
