module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Dot

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.DotInverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith
open VG.Impl.MlKem.AArch64 (mov)
open Inverse

def firstAdvance : List Instr :=
  [.addImm .x .x13 .x13 128,.addImm .x .x14 .x14 128,.addImm .x .x0 .x0 128,
   .addImm .x .x1 .x1 480,.subImm .x .x11 .x11 1]

def firstBlock (count : Nat) : List Instr :=
  inverseDotLoads count ++ firstArithmetic ++ firstAdvance

def setup : List Instr :=
  movW .x10 58728449 ++ ([.vop (.dup .s4 .v30 .x10)] : List Instr) ++ movW .x9 8380417 ++
  ([.vop (.dup .s4 .v31 .x9),.movz .x .x11 8 0] : List Instr)

def finalSetup : List Instr :=
  [.subImm .x .x0 .x0 1024,mov .x2 .x0,.movz .x .x12 8 0] ++ finalRoots

def core (count : Nat) : Prog isa :=
  .seq (.block setup) <| .seq (.loop (.block (firstBlock count)) (.nonzero .x .x11)) <|
    .seq (.block finalSetup) (.loop (.block Inverse.finalBody) (.nonzero .x .x12))

/-- dst, contiguous input families, unused scratch; the immutable folded table
and all arithmetic match the measured dot4/dot5/dot7 inverse helpers. -/
def staticCode (count : Nat) : Prog isa :=
  .seq (.block [mov .x13 .x1,mov .x14 .x2,.adrSym .x1 "VG_MLDSA_INV_FOLDED"]) (core count)

end VG.Impl.MlDsa.AArch64.Optimized.DotInverse
