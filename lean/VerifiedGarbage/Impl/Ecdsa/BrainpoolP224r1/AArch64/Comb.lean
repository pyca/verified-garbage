module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP224r1.HCombSTable
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombLC
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP224r1 signing on AArch64

Hamburg's signed comb (`CombLC.comb`): 8 rounds of 5 combs of 6 teeth 8 bits apart, over the table
`Impl.BrainpoolP224r1.hcombS` (5 rows of 32 points).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP224r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp224r1 with
  tbl := VG.Impl.BrainpoolP224r1.hcombS
  start := (0, 0)
  tsym := "VG_BRAINPOOLP224R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.AArch64.CombLC.comb combCfg "vg_brainpoolp224r1_comb_add" 6 5 8 0

/-- The comb's function, `vg_brainpoolp224r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp224r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP224r1
