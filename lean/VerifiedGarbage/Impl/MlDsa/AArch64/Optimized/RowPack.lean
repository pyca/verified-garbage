module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# ML-DSA on AArch64: rounding and packing a row of key generation

`code (a = x0, s = x1, pk = x2, sk = x3)`: with `t = a + s` modulo `q`, which
`Power2Round` splits into `t₁ 2¹³ + t₀`, the 320 bytes of `t₁` to `pk`, and the
416 bytes of `t₀` to `sk`.

A field of `t₀` is `2¹² − t₀`, which is `2¹² − t` modulo `2¹³`, and `t₁` is
`(t + 2¹² − 1) / 2¹³`, so neither needs the other. The fields of 16 coefficients
are joined by twos, in lanes of 32 and then 64 bits, and table lookups put their
bytes in order.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.RowPack

open VG VG.AArch64

/-! ## The constants -/

/-- The bytes of `t₁`'s 16 fields: 40 bits from each doubleword of two vectors. -/
def ones : List Nat := [0, 8, 16, 24].flatMap fun b => (List.range 5).map (b + ·)

/-- The bytes of `t₀`'s: 104 bits from each doubleword of two vectors, 48 of the first. -/
def zeros : List Nat := [0, 8].flatMap fun b => (List.range 6).map (b + ·) ++ (List.range 7).map (16 + b + ·)

def consts : List (VReg × (Nat → Nat)) :=
  [(.v16, fun i => 8380417 / 256 ^ (i % 4) % 256), (.v17, fun i => 4095 / 256 ^ (i % 4) % 256),
    (.v18, fun i => 4096 / 256 ^ (i % 2) % 256), (.v19, fun i => ones.getD i 0), (.v20, fun i => ones.getD (4 + i) 0),
    (.v21, fun i => zeros.getD i 0), (.v22, fun i => zeros.getD (10 + i) 0)]

/-- Eight bytes of `f`, from byte `i`. -/
def word (f : Nat → Nat) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (((List.range 8).map fun j => f (i + j) * 2 ^ (8 * j)).sum)

def name : String := "VG_MLDSA_ROW_PACK"

def words : List (BitVec 64) := consts.flatMap fun t => [word t.2 0, word t.2 8]

def load : List Instr :=
  (List.range 7).map fun i => .ldrqTbl (consts.getD i (.v0, fun _ => 0)).1 .x9 (16 * i) name words

/-! ## Sixteen coefficients -/

/-- `t`'s coefficients, to `d`, and `t₁`'s, to `e`. -/
def add (j : Nat) (d e : VReg) : List Instr :=
  [.ldrq d .x0 (16 * j), .ldrq e .x1 (16 * j), .vop (.add .s4 d d e), .vop (.sub .s4 e d .v16), .vop (.umin d d e),
    .vop (.add .s4 e d .v17), .vop (.shift .ushr .s4 e e 13)]

/-- Joins the fields of `b` bits in `d`'s halfwords, then its words. -/
def join (d e : VReg) (b : Nat) : List Instr :=
  [.vop (.rev .rev32h e d), .vop (.shift .sli .s4 d e b), .vop (.rev .rev64s e d), .vop (.shift .sli .d2 d e (2 * b))]

/-- The fields of `t₁`, in `v4`–`v7`. -/
def high : List Instr :=
  [.vop (.perm .uzp1 .h8 .v4 .v4 .v5), .vop (.perm .uzp1 .h8 .v5 .v6 .v7)] ++ join .v4 .v6 10 ++ join .v5 .v7 10 ++
  ([.vop (.tblN false 2 .v6 .v4 .v19), .vop (.tblN false 2 .v7 .v4 .v20), .strq .v6 .x2 0, .addImm .x .x2 .x2 4,
    .strq .v7 .x2 0, .addImm .x .x2 .x2 16] : List Instr)

/-- The fields of `t₀`, from `t` in `v0`–`v3`. -/
def low : List Instr :=
  [.vop (.perm .uzp1 .h8 .v0 .v0 .v1), .vop (.perm .uzp1 .h8 .v1 .v2 .v3),
    .vop (.sub .h8 .v0 .v18 .v0), .vop (.sub .h8 .v1 .v18 .v1)] ++ join .v0 .v2 13 ++ join .v1 .v3 13 ++
  ([.vop (.perm .zip1 .d2 .v2 .v0 .v1), .vop (.perm .zip2 .d2 .v1 .v0 .v1), .vop (.shift .ushr .d2 .v3 .v2 48),
    .vop (.shift .sli .d2 .v3 .v1 4), .vop (.tblN false 2 .v0 .v2 .v21), .vop (.tblN false 2 .v1 .v2 .v22),
    .strq .v0 .x3 0, .addImm .x .x3 .x3 10, .strq .v1 .x3 0, .addImm .x .x3 .x3 16] : List Instr)

def body : List Instr :=
  add 0 .v0 .v4 ++ add 1 .v1 .v5 ++ add 2 .v2 .v6 ++ add 3 .v3 .v7 ++ high ++ low ++
  ([.addImm .x .x0 .x0 64, .addImm .x .x1 .x1 64, .subImm .x .x10 .x10 1] : List Instr)

def code : Prog isa :=
  .seq (.block (([.adrSym .x9 name] : List Instr) ++ load ++ ([.movz .x .x10 16 0] : List Instr)))
    (.loop (.block body) (.nonzero .x .x10))

end VG.Impl.MlDsa.AArch64.Optimized.RowPack
