module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombSFix
public import VerifiedGarbage.Impl.Ecdsa.P384.RISCV64
public import VerifiedGarbage.Impl.P384.HComb6Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # `vg_p384_mul_g` on RISC-V

P-384's comb for `[k]G`: two rounds of 31 combs of 6 teeth and a top comb of
6, as one loop of 64 combs of 6 teeth (`CombS.Cfg.combFnXF`), with one XYZZ accumulator, over
P-384's table
(`Impl/P384/HComb6Table.lean`), then the results its last addition cannot
give, for `k` one of `717` and `n - 717`.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Ecdsa.RISCV64

/-- The table's symbol. -/
def p384Sym : String := "VG_P384_HCOMB6"

/-- The words of P-384's tables (`Impl/P384/HComb6Table.lean`: 32 rows of 32
entries), in Montgomery's form. -/
@[irreducible] def p384CombWords : List (BitVec 64) :=
  tcombWords 6 (2 ^ 384) Spec.P384.curve.p Impl.P384.hcomb6

def p384CombConsts : List (String × List (BitVec 64)) := [(p384Sym, p384CombWords)]

/-- `vg_p384_mul_g`, `[717]G` set after the comb. -/
def mulGP384 : Prog isa :=
  CombS.Cfg.combFnXF p384 p384Sym 6 31 (CombS.sC0 Spec.P384.curve.n 6 31 6) 717
    Impl.P384.hcomb6G717.1 Impl.P384.hcomb6G717.2

/-- The name of `vg_p384_mul_g`. -/
def mulGP384Name : String := "vg_p384_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
