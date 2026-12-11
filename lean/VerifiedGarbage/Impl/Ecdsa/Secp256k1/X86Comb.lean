module

public import VerifiedGarbage.Impl.Ecdsa.Secp256k1.X86
public import VerifiedGarbage.Impl.Secp256k1.HCombTable

/-! # secp256k1's fixed-base comb on 32-bit x86: Hamburg's signed comb of seven teeth -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86
open VG.X86

/-- The comb's tables, for Hamburg's signed comb (two rounds of 19 combs). -/
def secp256k1d : CombData := ⟨7, Impl.Secp256k1.hcomb, (0, 0), "VG_SECP256K1_COMB", false, true⟩

def secp256k1Comb : Cfg := { secp256k1 with comb := some secp256k1d }

/-- `vg_ecdsa_secp256k1_sign_k`. -/
def signSecp256k1Comb : Prog isa := secp256k1Comb.signComb

end VG.Impl.Ecdsa.X86
