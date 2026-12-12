module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP384r1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP384r1 signing on AArch64

Hamburg's signed comb with XYZZ additions (`CombZ.comb`): two rounds of 31 full combs of 6 teeth
2 bits apart and a top comb of 6, over the one table `Impl.BrainpoolP384r1.hcomb2` (31 rows of 32
points, then the top comb's 32).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP384r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp384r1 with
  tbl := VG.Impl.BrainpoolP384r1.hcomb2
  start := (0, 0)
  tsym := "VG_BRAINPOOLP384R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.AArch64.CombZ.comb combCfg 31 6

/-- The comb's function, `vg_brainpoolp384r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp384r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP384r1
