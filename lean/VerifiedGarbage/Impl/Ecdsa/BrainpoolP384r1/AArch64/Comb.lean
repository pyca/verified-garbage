module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP384r1.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP384r1 signing on AArch64

Hamburg's signed comb (`GeneralSum.hcomb`, 28 combs of 7 teeth 2 bits apart,
2 rounds) with complete general-curve RCB addition, over the 28 tables of
64 points of `Impl.BrainpoolP384r1.hcomb`. The selected point's negation scratch holds
3b once selection is complete.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp384r1 with
  tbl := VG.Impl.BrainpoolP384r1.hcomb
  start := (0, 0)
  tsym := "VG_BRAINPOOLP384R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.Verify.AArch64.GeneralSum.hcomb combCfg 28

/-- The comb's function, `vg_brainpoolp384r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp384r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP384r1
