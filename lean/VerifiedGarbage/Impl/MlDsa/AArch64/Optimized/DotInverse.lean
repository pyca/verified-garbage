module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Dot

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.DotInverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Arith
open VG.Impl.MlKem.AArch64 (mov)
open Inverse
open VG.Impl.AArch64Schedule (schedule)

def firstAdvance : List Instr :=
  [.addImm .x .x13 .x13 128,.addImm .x .x14 .x14 128,.addImm .x .x0 .x0 128,
   .addImm .x .x1 .x1 480,.subImm .x .x11 .x11 1]

/-- The products and the first pass over eight vectors. -/
def firstSlice (count : Nat) : List Instr := inverseDotLoads count ++ firstArithmetic

/-! The orders the instructions of `firstSlice` run in (`schedule`), found by timing many on Neoverse cores. -/

def order4 : List Nat :=
  [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 6, 6, 0, 1, 0, 4, 3, 3, 3, 0, 0, 150, 2, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 0, 6, 1, 5, 0, 4, 0, 3, 4, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 6, 1, 5, 0, 0, 0, 0, 1, 1, 2,
    1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 4, 4, 4, 4, 0, 0, 2, 3, 2, 3, 2, 0, 0, 0, 0, 1, 0, 1, 0, 7, 0,
    1, 4, 0, 4, 3, 4, 0, 2, 2, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 5, 5, 0, 5, 4, 4, 4, 5, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 7, 6, 0, 0, 5, 4, 4, 0, 0, 2, 3, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 7, 7, 0, 1, 5, 5, 0, 0,
    0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 1, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0,
    0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 13,
    0, 9, 0, 0, 9, 0, 0, 0, 0, 0, 0, 3, 2, 0, 1]

def order5 : List Nat :=
  [1, 0, 207, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 5, 0, 5, 0, 0, 2, 3, 2, 3, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 1, 0, 3, 3, 4, 3, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0,
    0, 0, 1, 6, 5, 0, 5, 0, 3, 4, 3, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 5, 0, 0, 4, 3, 3,
    3, 0, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 0, 0, 7, 0, 0, 4, 5, 4, 4, 4, 5, 0, 0, 2, 3, 2, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 7, 6, 1, 0, 4, 0, 3, 4, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 7, 1,
    0, 4, 5, 0, 3, 4, 3, 3, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 1, 5, 5, 5, 10, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 3,
    0, 0, 0, 1, 1, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 5, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 4,
    3, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 10, 0, 0, 8,
    10, 0, 0, 0, 0, 0, 0, 2, 2]

def order7 : List Nat :=
  [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 248, 0, 1, 0, 6, 0, 1, 1, 0, 0,
    1, 2, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 0, 3, 4, 3, 3,
    3, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 7, 6, 0, 0, 0, 4, 0, 0, 0, 0,
    1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 6, 0, 4, 4, 0, 3, 3, 0, 2, 3, 2,
    2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 6, 5, 0, 0, 4, 3, 4, 3, 4, 0, 0, 1, 1,
    1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 4, 0, 3, 3, 4, 0, 2, 2, 2, 0, 1, 0, 0,
    0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 7, 6, 0, 0, 5, 4, 5, 4, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 7, 7, 0, 1, 5, 5, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 0, 0, 0, 3, 0, 0, 0, 1, 1, 0, 0, 5, 0,
    3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 5, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2,
    0, 1, 1, 1, 4, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 1, 1, 1, 0, 3, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 9, 10, 0, 0, 0, 0, 0, 4, 0, 0,
    2, 0, 1]

def order (count : Nat) : List Nat :=
  if count = 4 then order4 else if count = 5 then order5 else if count = 7 then order7 else []

def firstBlock (count : Nat) : List Instr :=
  schedule (order count) (firstSlice count) ++ firstAdvance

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
