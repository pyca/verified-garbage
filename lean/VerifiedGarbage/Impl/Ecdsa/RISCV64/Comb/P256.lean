module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombSFix
public import VerifiedGarbage.Impl.Ecdsa.P256.RISCV64
public import VerifiedGarbage.Impl.P256.HComb6Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # `vg_p256_mul_g` on RISC-V: `[k]G` by the comb with one XYZZ accumulator -/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Ecdsa.RISCV64

/-- The table's symbol. -/
def p256Sym : String := "VG_P256_HCOMB6"

/-- The words of P-256's tables (`Impl/P256/HComb6Table.lean`: 21 rows of 32
entries and the top comb's of 2), in Montgomery's form. -/
@[irreducible] def p256CombWords : List (BitVec 64) :=
  tcombWords 4 (2 ^ 256) Spec.P256.curve.p Impl.P256.hcomb6

def p256CombConsts : List (String × List (BitVec 64)) := [(p256Sym, p256CombWords)]

/-- `vg_p256_mul_g`. -/
def mulGP256 : Prog isa :=
  CombS.Cfg.combFnG p256 p256Sym 6 21 2 (CombS.sC0 Spec.P256.curve.n 6 21 2)

/-- The name of `vg_p256_mul_g`. -/
def mulGP256Name : String := "vg_p256_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
