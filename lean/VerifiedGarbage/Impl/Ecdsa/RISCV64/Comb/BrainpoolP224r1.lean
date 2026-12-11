module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.RISCV64
public import VerifiedGarbage.Impl.BrainpoolP224r1.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # `vg_brainpoolp224r1_mul_g` on RISC-V: `[k]G` by the comb, for any `a` -/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Ecdsa.RISCV64

/-- The table's symbol. -/
def brainpoolP224r1Sym : String := "VG_BRAINPOOLP224R1_HCOMB"

/-- The words of brainpoolP224r1's tables (`Impl/BrainpoolP224r1/HCombTable.lean`, 16 combs),
in Montgomery's form. -/
@[irreducible] def brainpoolP224r1CombWords : List (BitVec 64) :=
  tcombWords 4 (2 ^ 256) Spec.BrainpoolP224r1.curve.p Impl.BrainpoolP224r1.hcomb

def brainpoolP224r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolP224r1Sym, brainpoolP224r1CombWords)]

/-- `vg_brainpoolp224r1_mul_g`. -/
def mulGBrainpoolP224r1 : Prog isa :=
  CombH.Cfg.combFn brainpoolp224r1 brainpoolP224r1Sym (CombForm.ofA Spec.BrainpoolP224r1.curve.p Spec.BrainpoolP224r1.curve.a) 16
    (CombH.hC0 Spec.BrainpoolP224r1.curve.n 16)

/-- The name of `vg_brainpoolp224r1_mul_g`. -/
def mulGBrainpoolP224r1Name : String := "vg_brainpoolp224r1_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
