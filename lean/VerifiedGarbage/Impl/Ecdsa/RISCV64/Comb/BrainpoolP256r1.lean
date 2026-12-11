module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.RISCV64
public import VerifiedGarbage.Impl.BrainpoolP256r1.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # `vg_brainpoolp256r1_mul_g` on RISC-V: `[k]G` by the comb, for any `a` -/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Ecdsa.RISCV64

/-- The table's symbol. -/
def brainpoolP256r1Sym : String := "VG_BRAINPOOLP256R1_HCOMB"

/-- The words of brainpoolP256r1's tables (`Impl/BrainpoolP256r1/HCombTable.lean`, 19 combs),
in Montgomery's form. -/
@[irreducible] def brainpoolP256r1CombWords : List (BitVec 64) :=
  tcombWords 4 (2 ^ 256) Spec.BrainpoolP256r1.curve.p Impl.BrainpoolP256r1.hcomb

def brainpoolP256r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolP256r1Sym, brainpoolP256r1CombWords)]

/-- `vg_brainpoolp256r1_mul_g`. -/
def mulGBrainpoolP256r1 : Prog isa :=
  CombH.Cfg.combFn brainpoolp256r1 brainpoolP256r1Sym (CombForm.ofA Spec.BrainpoolP256r1.curve.p Spec.BrainpoolP256r1.curve.a) 19
    (CombH.hC0 Spec.BrainpoolP256r1.curve.n 19)

/-- The name of `vg_brainpoolp256r1_mul_g`. -/
def mulGBrainpoolP256r1Name : String := "vg_brainpoolp256r1_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
