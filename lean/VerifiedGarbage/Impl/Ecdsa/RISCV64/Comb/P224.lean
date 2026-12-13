module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.CombSFix
public import VerifiedGarbage.Impl.Ecdsa.P224.RISCV64
public import VerifiedGarbage.Impl.P224.HComb2Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-! # `vg_p224_mul_g` on RISC-V

P-224's comb for `[k]G`: two rounds of 18 combs of 6 teeth and a top comb of
4, as one loop with one XYZZ accumulator (`CombS.Cfg.combFnXG`), over P-224's table
(`Impl/P224/HComb2Table.lean`), then the results its last addition cannot
give, for `k` one of `1235` and `n - 1235`. A module of its own, as P-224's curve (`Impl/Ecdsa/P224/RISCV64.lean`)
imports the windows, which import the comb.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass

/-- The table's symbol. -/
def p224Sym : String := "VG_P224_HCOMB2"

/-- The words of P-224's tables (`Impl/P224/HComb2Table.lean`: 18 rows of 32
entries and the top comb's of 8), in Montgomery's form. -/
@[irreducible] def p224CombWords : List (BitVec 64) :=
  tcombWords 4 (2 ^ 256) Spec.P224.curve.p Impl.P224.hcomb2

def p224CombConsts : List (String × List (BitVec 64)) := [(p224Sym, p224CombWords)]

/-- `vg_p224_mul_g`, `[1235]G` set after the comb. -/
def mulGP224 : Prog isa :=
  CombS.Cfg.combFnXG p224 p224Sym 6 18 4 (CombS.sC0 Spec.P224.curve.n 6 18 4) 1235
    Impl.P224.hcomb2G1235.1 Impl.P224.hcomb2G1235.2

/-- The name of `vg_p224_mul_g`. -/
def mulGP224Name : String := "vg_p224_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
