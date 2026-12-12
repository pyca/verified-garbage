module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP512r1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombCall

/-! # Fixed-base brainpoolP512r1 signing on AArch64

Hamburg's signed comb with XYZZ additions (`CombZ.comb`): two rounds of 42 full combs of 6 teeth
2 bits apart and a top comb of 4, over the one table `Impl.BrainpoolP512r1.hcomb2` (42 rows of 32
points, then the top comb's 8).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP512r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp512r1 with
  tbl := VG.Impl.BrainpoolP512r1.hcomb2
  start := (0, 0)
  tsym := "VG_BRAINPOOLP512R1_HCOMB" }

def comb : Prog isa := Impl.Ecdsa.AArch64.CombZ.comb combCfg 42 4

/-- The comb's function, `vg_brainpoolp512r1_comb`, which the signature and the public key call. -/
def combG : Prog isa := combCall "vg_brainpoolp512r1_comb" (.lane .v29) comb

def signComb : Prog isa := combCfg.signWith combG

end VG.Impl.Ecdsa.AArch64.BrainpoolP512r1
