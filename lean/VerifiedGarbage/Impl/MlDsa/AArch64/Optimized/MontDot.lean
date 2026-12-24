module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Dot

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.MontDot
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith
open VG.Impl.MlKem.AArch64 (mov)

def setup : List Instr :=
  [mov .x13 .x1,mov .x14 .x2] ++
  (movW .x10 58728449 ++ ([.vop (.dup .s4 .v30 .x10)] : List Instr) ++ movW .x9 8380417 ++
  ([.vop (.dup .s4 .v31 .x9),.movz .x .x12 64 0] : List Instr))

def body (n : Nat) : List Instr :=
  dotLoad n .v16 0 ++
  ([.strq .v16 .x0 0,.addImm .x .x0 .x0 16,.addImm .x .x13 .x13 16,
    .addImm .x .x14 .x14 16,.subImm .x .x12 .x12 1] : List Instr)

/-- The Montgomery-scaled sum of `n` products, signed and within `q`. -/
def dot (n : Nat) : Prog isa :=
  .seq (.block setup) (.loop (.block (body n)) (.nonzero .x .x12))

end VG.Impl.MlDsa.AArch64.Optimized.MontDot
