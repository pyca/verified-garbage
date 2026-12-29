module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP256r1.HCombSTable
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP256r1 signing on AArch64

Hamburg's signed comb (`CombL.comb`): 3 rounds of 15 combs of 6 teeth 3 bits apart, over the table
`Impl.BrainpoolP256r1.hcombS` (15 rows of 32 points).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP256r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp256r1 with
  tbl := VG.Impl.BrainpoolP256r1.hcombS
  start := (0, 0)
  tsym := "VG_BRAINPOOLP256R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.AArch64.CombL.comb combCfg 6 15 3 0

/-- The comb's function, `vg_brainpoolp256r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp256r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP256r1
