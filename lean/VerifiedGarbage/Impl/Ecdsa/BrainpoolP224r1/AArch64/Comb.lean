module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP224r1.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP224r1 signing on AArch64

Hamburg's signed comb (`GeneralSum.hcomb`, 16 combs of 7 teeth 2 bits apart,
2 rounds) with complete general-curve RCB addition, over the 16 tables of
64 points of `Impl.BrainpoolP224r1.hcomb`. The selected point's negation scratch holds
3b once selection is complete.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP224r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp224r1 with
  tbl := VG.Impl.BrainpoolP224r1.hcomb
  start := (0, 0)
  tsym := "VG_BRAINPOOLP224R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.Verify.AArch64.GeneralSum.hcomb combCfg 16

/-- The comb's function, `vg_brainpoolp224r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp224r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP224r1
