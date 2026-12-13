module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.X86
public import VerifiedGarbage.Impl.BrainpoolP256r1.HComb2Table

/-! # brainpoolP256r1's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSL` -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 21 rows of six teeth and the top comb's of 2 (`TCombCfg.combSL`). -/
def brainpoolp256r1d : CombData := ⟨6, Impl.BrainpoolP256r1.hcomb2, (0, 0), "VG_BRAINPOOLP256R1_COMB", false, true⟩

def brainpoolp256r1Comb : Cfg :=
  { brainpoolp256r1 with comb := some brainpoolp256r1d, short := some (21, 2), looped := true }

/-- `vg_ecdsa_brainpoolp256r1_sign_k`. -/
def signBrainpoolP256r1Comb : Prog isa := brainpoolp256r1Comb.signComb

end VG.Impl.Ecdsa.X86
