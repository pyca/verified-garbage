module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.WindowA
public import VerifiedGarbage.Impl.Weierstrass.RISCV64.Gen4
public import VerifiedGarbage.Impl.Weierstrass.RISCV64.BrainpoolP224r1Field
public import VerifiedGarbage.Impl.Weierstrass.RISCV64.BrainpoolP224r1Order
public import VerifiedGarbage.Spec.BrainpoolP224r1

/-! # brainpoolp224r1 on RISC-V: four-word field elements and scalars, and `vg_brainpoolp224r1_mul` -/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64

open VG.RISCV64

/-- The functions of brainpoolP224r1's `p`. -/
def brainpoolp224r1Field : Weierstrass.RISCV64.Field :=
  ⟨Impl.Weierstrass.Mont.brainpoolp224r1p, Weierstrass.RISCV64.BrainpoolP224r1Field.mulFn,
    Weierstrass.RISCV64.BrainpoolP224r1Field.addFn, Weierstrass.RISCV64.BrainpoolP224r1Field.subFn,
    Weierstrass.RISCV64.BrainpoolP224r1Field.mulFnA, Weierstrass.RISCV64.BrainpoolP224r1Field.addFnA,
    Weierstrass.RISCV64.BrainpoolP224r1Field.subFnA⟩

/-- The functions of brainpoolP224r1's `n`. -/
def brainpoolp224r1Order : Weierstrass.RISCV64.Field :=
  ⟨Impl.Weierstrass.Mont.brainpoolp224r1n, Weierstrass.RISCV64.BrainpoolP224r1Order.mulFn,
    Weierstrass.RISCV64.BrainpoolP224r1Order.addFn, Weierstrass.RISCV64.BrainpoolP224r1Order.subFn,
    Weierstrass.RISCV64.BrainpoolP224r1Order.mulFnA, Weierstrass.RISCV64.BrainpoolP224r1Order.addFnA,
    Weierstrass.RISCV64.BrainpoolP224r1Order.subFnA⟩

/-- brainpoolP224r1 as the code has it: `a ≠ -3`, so verification adds by the
complete addition for any `a` (`am3 := false`). -/
def brainpoolp224r1 : Cfg := { n := 4, C := Spec.BrainpoolP224r1.curve, FP := brainpoolp224r1Field, am3 := false }

/-- `vg_brainpoolp224r1_mul`, by four-bit windows with the Jacobian doubling for
any `a` (`Impl/Ecdsa/RISCV64/WindowA.lean`). -/
def mulBrainpoolP224r1 : Prog isa := WindowA.Cfg.mulFn brainpoolp224r1 Impl.Weierstrass.dblJa

end VG.Impl.Ecdsa.RISCV64
