module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP384r1.HCombSTable
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombLC
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP384r1 signing on AArch64

Hamburg's signed comb (`CombLC.comb`): 14 rounds of 4 combs of 7 teeth 14 bits apart, over the table
`Impl.BrainpoolP384r1.hcombS` (4 rows of 64 points).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp384r1 with
  tbl := VG.Impl.BrainpoolP384r1.hcombS
  start := (0, 0)
  tsym := "VG_BRAINPOOLP384R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.AArch64.CombLC.comb combCfg "vg_brainpoolp384r1_comb_add" 7 4 14 67

/-- The comb's function, `vg_brainpoolp384r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp384r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP384r1
