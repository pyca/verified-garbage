module
public import VerifiedGarbage.Impl.Ed25519.AArch64.Word


/-! Points in bounded tables; x8 is the current public entry pointer. -/

@[expose] public section

namespace VG.Impl.Ed25519.AArch64
open VG.AArch64

def tableWords (dst : Nat) : List Instr :=
  [.stp .x4 .x5 .x8 dst, .stp .x6 .x7 .x8 (dst + 16)]

def fromTableWords (src : Nat) : List Instr :=
  [.ldp .x4 .x5 .x8 src, .ldp .x6 .x7 .x8 (src + 16)]

def pointToTable : List Instr :=
  (List.range 4).flatMap fun j =>
    loads (64 + 32 * j) .x4 .x5 .x6 .x7 ++ tableWords (32 * j)

def pointFromTable : List Instr :=
  (List.range 4).flatMap fun j =>
    fromTableWords (32 * j) ++ stores (64 + 32 * j) .x4 .x5 .x6 .x7

def tableAddr (off : Nat) : List Instr :=
  [.lsl .x .x8 .x19 7, .add .x .x8 .x8 .x0] ++ const64 .x3 (BitVec.ofNat 64 off) ++
    [.add .x .x8 .x8 .x3]

end VG.Impl.Ed25519.AArch64
