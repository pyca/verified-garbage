module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Round.Round
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentUnpack

/-!
# ML-DSA on AArch64: the encoding of `w₁`

* `highPack g` (`(r = x0, out = x1)`) writes `SimpleBitPack` of the `HighBits` of
  the coefficients of `r`, for `γ₂ = g`.
* `useHintPack` (`vg_mldsa_usehint_pack(out = x0, h = x1, r = x2, gamma2 = w3)`)
  writes `SimpleBitPack` of their `UseHint` with the hints `h`, each 0 or 1.

Both take 32 coefficients at a time, 16 in each `half`. For a coefficient `a`,
let `t = ⌈a/γ₂⌉ - 1`: then `HighBits` is `⌊(t + 1)/2⌋` modulo `m = (q - 1)/(2γ₂)`,
and `r₀ > 0` exactly when `t` is even, so `UseHint` is `⌊((t ⊕ h) + 1)/2⌋` modulo `m`.
As 256 divides `γ₂`, `t` is a function of `⌊(a - 1)/256⌋`, a halfword: the high
byte of its `sqrdmulh` by `2³¹/γ₂` (`cells`), which 16 coefficients have in one
register.

There is no branch on data: the function that takes `γ₂` branches once on it,
and every address depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.W1

open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Round
open VG.Impl.MlDsa.AArch64.Optimized.ResidentMask.Unpack (byteIndices splat)

/-- What is subtracted from a coefficient: 1, or 257 where `sqrdmulh`'s rounding needs it. -/
def wK (g : Nat) : Nat := if g = g32 then 257 else 1

/-- The multiplier, `2³¹/γ₂`. -/
def wM (g : Nat) : Nat := if g = g32 then 8200 else 22550

/-- The bytes `tbl` takes for a halfword: bytes 1 and 2 of each word. -/
def midIdx : List Nat := (List.range 16).map fun i => 2 * i + 1 - i % 2

/-- `x - 1` modulo 44, for `x ≤ 45`: bytes `16 k` to `16 k + 15`. -/
def mod44 (k : Nat) : List Nat := (List.range 16).map fun i => if k + i = 0 then 43 else if 16 * k + i < 45 then 16 * k + i - 1 else 0

/-- The three low bytes of each word: the first 16 of them, from two registers, and the 8 others, from the second. -/
def lowIdx : List Nat := (List.range 16).map fun i => 4 * (i / 3) + i % 3
def restIdx : List Nat := (List.range 16).map fun i => if i < 8 then 4 * ((i + 4) / 3) + (i + 4) % 3 else 255

def constants (g : Nat) : List Instr :=
  splat .v16 (wK g) ++ (byteIndices .v17 midIdx ++ (splat .v18 (65537 * wM g) ++
    (if g = g32 then splat .v19 0x01010101 else
      splat .v19 0x03030303 ++ (byteIndices .v20 (mod44 0) ++ (byteIndices .v21 (mod44 1) ++ (byteIndices .v22 (mod44 2) ++
        (byteIndices .v23 lowIdx ++ byteIndices .v24 restIdx)))))))

/-- 64 bytes. -/
def loads (src : Reg) (o : Nat) : List Instr :=
  [.ldrq .v0 src o, .ldrq .v1 src (o + 16), .ldrq .v2 src (o + 32), .ldrq .v3 src (o + 48)]

/-- `t` of 16 coefficients, in the bytes of `x`. -/
def cells (x : VReg) (o : Nat) : List Instr :=
  loads .x0 o ++ ([.vop (.sub .s4 .v0 .v0 .v16), .vop (.sub .s4 .v1 .v1 .v16), .vop (.sub .s4 .v2 .v2 .v16),
    .vop (.sub .s4 .v3 .v3 .v16), .vop (.tblN false 2 .v0 .v0 .v17), .vop (.tblN false 2 .v2 .v2 .v17),
    .vop (.mulH .sqrdmulh .v0 .v0 .v18), .vop (.mulH .sqrdmulh .v2 .v2 .v18), .vop (.perm .uzp2 .b16 x .v0 .v2)] : List Instr)

/-- `x ⊕ h` for 16 hints. -/
def hints (x : VReg) (o : Nat) : List Instr :=
  loads .x4 o ++ ([.vop (.perm .uzp1 .h8 .v0 .v0 .v1), .vop (.perm .uzp1 .h8 .v2 .v2 .v3), .vop (.perm .uzp1 .b16 .v0 .v0 .v2),
    .vop (.logic .eor x x .v0)] : List Instr)

/-- The fields of `x`: modulo 16 only in their low four bits, modulo 44 joined in groups of four. -/
def join (g : Nat) (x : VReg) : List Instr :=
  ([.vop (.add .b16 x x .v19), .vop (.shift .ushr .b16 x x 1)] : List Instr) ++
    if g = g32 then [] else [.vop (.tblN false 3 x .v20 x), .vop (.shift .ushr .h8 .v0 x 8), .vop (.shift .sli .h8 x .v0 6),
      .vop (.shift .ushr .s4 .v0 x 16), .vop (.shift .sli .s4 x .v0 12)]

def half (u : Bool) (g : Nat) (x : VReg) (o : Nat) : List Instr :=
  cells x o ++ ((if u then hints x o else []) ++ join g x)

/-- The fields of 32 coefficients to `[x1]`. -/
def put (g : Nat) : List Instr :=
  if g = g32 then [.vop (.perm .uzp1 .b16 .v0 .v4 .v5), .vop (.perm .uzp2 .b16 .v1 .v4 .v5), .vop (.shift .sli .b16 .v0 .v1 4), .strq .v0 .x1 0]
  else [.vop (.tblN false 2 .v0 .v4 .v23), .vop (.tbl .v1 .v5 .v24), .strq .v0 .x1 0, .umov .x .x9 .v1 0, .str .x .x9 .x1 16]

def advance (u : Bool) (g : Nat) : List Instr :=
  (if u then [.addImm .x .x4 .x4 128] else []) ++
    ([.addImm .x .x0 .x0 128, .addImm .x .x1 .x1 (if g = g32 then 16 else 24), .subImm .x .x11 .x11 1] : List Instr)

def code (u : Bool) (g : Nat) : Prog isa :=
  .seq (.block (constants g ++ ([.movz .x .x11 8 0] : List Instr)))
    (.loop (.block (half u g .v4 0 ++ (half u g .v5 64 ++ (put g ++ advance u g)))) (.nonzero .x .x11))

def highPack (g : Nat) : Prog isa := code false g

def useHintPack : Prog isa :=
  .seq (.block [.addImm .x .x4 .x1 0, .addImm .x .x1 .x0 0, .addImm .x .x0 .x2 0]) (zext .x3 (onGamma .x3 .x6 (code true)))

end VG.Impl.MlDsa.AArch64.Optimized.W1
