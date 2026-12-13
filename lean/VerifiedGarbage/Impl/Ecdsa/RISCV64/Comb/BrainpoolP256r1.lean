module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombSFix
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP256r1.RISCV64
public import VerifiedGarbage.Impl.BrainpoolP256r1.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # `vg_brainpoolp256r1_mul_g` on RISC-V: `[k]G` by the comb, for any `a` -/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Ecdsa.RISCV64

/-- The table's symbol. -/
def brainpoolP256r1Sym : String := "VG_BRAINPOOLP256R1_HCOMB2"

/-- The words of brainpoolP256r1's tables (`Impl/BrainpoolP256r1/HComb2Table.lean`: 21 rows of
32 entries and the top comb's of 2), in Montgomery's form. -/
@[irreducible] def brainpoolP256r1CombWords : List (BitVec 64) :=
  tcombWords 4 (2 ^ 256) Spec.BrainpoolP256r1.curve.p Impl.BrainpoolP256r1.hcomb2

def brainpoolP256r1CombConsts : List (String × List (BitVec 64)) :=
  [(brainpoolP256r1Sym, brainpoolP256r1CombWords)]

/-- `vg_brainpoolp256r1_mul_g`. -/
def mulGBrainpoolP256r1 : Prog isa :=
  CombS.Cfg.combFnG brainpoolp256r1 brainpoolP256r1Sym 6 21 2 (CombS.sC0 Spec.BrainpoolP256r1.curve.n 6 21 2)

/-- The name of `vg_brainpoolp256r1_mul_g`. -/
def mulGBrainpoolP256r1Name : String := "vg_brainpoolp256r1_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
