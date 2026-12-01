module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.AArch64
public import VerifiedGarbage.Impl.BrainpoolP224r1.CombTable7
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral

/-! # Fixed-base brainpoolP224r1 signing on AArch64

The constant-time comb uses complete general-curve RCB addition, over the
37 tables of the four words' 7-bit windows. The selected point's negation
scratch holds 3b once selection is complete.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64.BrainpoolP224r1

open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

def combCfg : Cfg := { brainpoolp224r1 with
  tbl := VG.Impl.BrainpoolP224r1.comb7
  start := VG.Impl.BrainpoolP224r1.comb7Start
  tsym := "VG_BRAINPOOLP224R1_COMB7" }

def b3 : Nat := combCfg.mont (3 * combCfg.C.b)

def comb : Prog isa := combCfg.combCfg.generalComb b3 (Mont.regsName combCfg.n combCfg.C.p)

def signComb : Prog isa := combCfg.signWith comb

end VG.Impl.Ecdsa.AArch64.BrainpoolP224r1
