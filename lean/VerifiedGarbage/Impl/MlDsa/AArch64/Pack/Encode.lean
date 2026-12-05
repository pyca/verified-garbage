module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Pack.Stream
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentUnpack
public import VerifiedGarbage.Impl.MlKem.AArch64.Basic

/-!
# ML-DSA on AArch64: `vg_mldsa_simple_bit_pack`, `vg_mldsa_bit_pack`, `vg_mldsa_bit_unpack` and `vg_mldsa_unpack_t1`

Each branches on its public length argument (which its contract makes
`32 d`) to a loop of `Stream.lean` for that width `d`, with groups of `c`
coefficients and `nb` bytes: `(d, c, nb)` is `(3, 8, 3)`, `(4, 2, 1)`,
`(6, 4, 3)`, `(10, 4, 5)`, `(13, 8, 13)`, `(18, 4, 9)` or `(20, 2, 5)`. The
widths `a` and `b` themselves are 32-bit arguments that the code never
reads: the length determines them.

* `simpleBitPack(f = x0, b = w1, out = x2, len = x3)`: the value of a
  coefficient is the coefficient.
* `bitPack(f = x0, a = w1, b = w2, out = x3, len = x4)` (`out` moved to
  `x2`): the value of a reduced coefficient `x` is `b - (x mod± q)`, which
  is `b - x` if `x ≤ b` and `b - x + q` otherwise: `b - x` in 64 bits (`b`
  in `x12`), plus `q` (in `x13`) times its sign bit (`madd`).
* `bitUnpack(v = x0, len = x1, a = w2, b = w3, f = x4)`: the coefficient of
  a field `x` is `b - x` modulo `q`, computed the same way, or 16 at a time in
  vector registers (`Optimized/ResidentUnpack.lean`) for fields of 18 or 20 bits.
* `unpackT1(v = x0, f = x1)`: the coefficient of a 10-bit field `x` is
  `x · 2¹³` (less than `q`), 16 at a time in vector registers: the two bytes
  that hold a field, multiplied by the power of 2 that moves it to bit 13, and
  masked.

Every address and branch depends only on the pointers and the length.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Pack

open VG.AArch64
open VG.Impl.MlKem.AArch64 (movImm mov)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentMask.Unpack (byteIndices vector splat)

/-- `p` if `r = v` (for `v < 4096`), else `e`. Uses `x9`. -/
def sel (r : Reg) (v : Nat) (p e : Prog isa) : Prog isa :=
  .seq (.block [.subImm .x .x9 r v]) (.ite (.zero .x .x9) p e)

/-! ## `vg_mldsa_simple_bit_pack` -/

/-- Coefficient `j` of the group at `x0`, into `x10`. -/
def sbpLd (j : Nat) : List Instr := [.ldr .w .x10 .x0 (4 * j)]

def simpleBitPack : Prog isa :=
  sel .x3 128 (packLoop sbpLd 4 2 1) (sel .x3 192 (packLoop sbpLd 6 4 3) (packLoop sbpLd 10 4 5))

/-! ## `vg_mldsa_bit_pack` -/

/-- `b - (x mod± q)` of the coefficient `x` `j` of the group at `x0`, into
`x10`, for `b` in `x12` and `q` in `x13`. Uses `x14`. -/
def bpLd (j : Nat) : List Instr :=
  [.ldr .w .x10 .x0 (4 * j), .sub .x .x10 .x12 .x10, .lsr .x .x14 .x10 63, .madd .x .x10 .x14 .x13 .x10]

/-- The loop for `b = B`. -/
def bpWidth (B d c nb : Nat) : Prog isa := .seq (.block (movImm .x12 (BitVec.ofNat 64 B))) (packLoop bpLd d c nb)

def bitPack : Prog isa :=
  .seq (.block (mov .x2 .x3 :: movImm .x13 (BitVec.ofNat 64 qNat)))
    (sel .x4 96 (bpWidth 2 3 8 3)
      (sel .x4 128 (bpWidth 4 4 2 1)
        (sel .x4 416 (bpWidth 4096 13 8 13)
          (sel .x4 576 (bpWidth 131072 18 4 9) (bpWidth 524288 20 2 5)))))

/-! ## `vg_mldsa_bit_unpack` -/

/-- `b - x` modulo `q` of the field `x` in `x10`, for `b` in `x12` and `q` in
`x13`, to coefficient `j` of the group at `x4`. Uses `x14`. -/
def buFin (j : Nat) : List Instr :=
  [.sub .x .x10 .x12 .x10, .lsr .x .x14 .x10 63, .madd .x .x10 .x14 .x13 .x10, .str .w .x10 .x4 (4 * j)]

/-- The loop for `b = B`. -/
def buWidth (B d c nb : Nat) : Prog isa := .seq (.block (movImm .x12 (BitVec.ofNat 64 B))) (unpackLoop buFin d c nb)

/-- The fields of `d` bits (18 or 20), in vector registers. -/
def buVec (d : Nat) : Prog isa :=
  .seq (.block (Optimized.ResidentMask.Unpack.init d))
    (.loop (.block (Optimized.ResidentMask.Unpack.body d)) (.nonzero .x .x11))

def bitUnpack : Prog isa :=
  .seq (.block (movImm .x13 (BitVec.ofNat 64 qNat)))
    (sel .x1 96 (buWidth 2 3 8 3)
      (sel .x1 128 (buWidth 4 4 2 1)
        (sel .x1 416 (buWidth 4096 13 8 13)
          (sel .x1 576 (buVec 18) (buVec 20)))))

/-! ## `vg_mldsa_unpack_t1` -/

/-- The table that gathers group `g` of four fields: for each, the two bytes that hold it. The last
group is of the vector 4 bytes on. -/
def t1Idx (g : Nat) : List Nat :=
  (List.range 16).map fun k => if k % 4 < 2 then (if g = 3 then 11 else 5 * g) + k / 4 + k % 4 else 255

/-- The tables, the factors `2^(13 - 2e)` that align field `e` of a group, the mask, and the number of
iterations. -/
def t1Init : List Instr :=
  byteIndices .v5 (t1Idx 0) ++ byteIndices .v6 (t1Idx 1) ++ byteIndices .v7 (t1Idx 2) ++ byteIndices .v16 (t1Idx 3) ++
    vector .v18 [8192, 2048, 512, 128] ++ splat .v17 (1023 * 8192) ++ ([.movz .x .x11 16 0] : List Instr)

/-- Group `g`, whose bytes `t` gathers from `r`, to `x1`. -/
def t1Group (g : Nat) (r t : VReg) : List Instr :=
  [.vop (.tbl .v4 r t), .vop (.mul .v4 .v4 .v18), .vop (.logic .and .v4 .v4 .v17), .strq .v4 .x1 (16 * g)]

/-- 16 fields, of 20 bytes. -/
def t1Body : List Instr :=
  ([.ldrq .v0 .x0 0, .addImm .x .x9 .x0 4, .ldrq .v1 .x9 0] : List Instr) ++ t1Group 0 .v0 .v5 ++ t1Group 1 .v0 .v6 ++
    t1Group 2 .v0 .v7 ++ t1Group 3 .v1 .v16 ++
    ([.addImm .x .x0 .x0 20, .addImm .x .x1 .x1 64, .subImm .x .x11 .x11 1] : List Instr)

def unpackT1 : Prog isa := .seq (.block t1Init) (.loop (.block t1Body) (.nonzero .x .x11))

end VG.Impl.MlDsa.AArch64.Pack
