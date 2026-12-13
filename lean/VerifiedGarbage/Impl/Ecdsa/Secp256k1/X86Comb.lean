module

public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86
public import VerifiedGarbage.Impl.Secp256k1.HComb2Table

/-! # secp256k1's fixed-base comb on 32-bit x86: the comb of `TCombCfg.combSL` -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's table: 21 rows of six teeth and the top comb's of 2 (`TCombCfg.combSL`). -/
def secp256k1d : CombData := ⟨6, Impl.Secp256k1.hcomb2, (0, 0), "VG_SECP256K1_COMB", false, true⟩

def secp256k1Comb : Cfg :=
  { secp256k1 with comb := some secp256k1d, short := some (21, 2), looped := true }

/-- `vg_ecdsa_secp256k1_sign_k`. -/
def signSecp256k1Comb : Prog isa := secp256k1Comb.signComb

end VG.Impl.Ecdsa.X86
