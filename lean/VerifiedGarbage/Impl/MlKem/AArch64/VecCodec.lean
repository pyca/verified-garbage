module

public import VerifiedGarbage.Impl.MlKem.AArch64.Basic

/-!
# ML-KEM codecs of polynomials stored with 16 bits, on AArch64

`ByteEncode_d ∘ Compress_d` and `Decompress_d ∘ ByteDecode_d` for every width `d` of ML-KEM (1,
4, 5, 10 and 11), and `ByteEncode₁₂` and `ByteDecode₁₂`, on eight coefficients per vector.
Each is a loop (`Codec`) that loads vectors, computes on them (`ops`) and stores them:

* `Compress_d(x)` for signed `x` that need not be reduced, so that neither need a sum or a
  difference: `SQDMULH` by `2¹⁵ · 2ᵏ / q` and a shift give the quotient, rounded and exact
  for `d` 1 and 4 (`cmpLo`), and rounded down and at most one too small for the others, where
  the sign of the remainder corrects it (`cmpHi`). `addCompress d` compresses the sum of two
  polynomials, and `subCompress1` their difference with `d` 1.
* `ByteEncode₁₂` of signed coefficients, made least residues first (`canon`).
* Packing (`pack`): the field of each lane at its top (SHL), then neighbours joined, a lane of
  twice the size at a time (TRN1, which copies the lower one next to it, and SRI), and the
  bytes of the result picked by TBL.
* Unpacking (`fields`): TBL puts the bytes of a field in its lane, MUL by a power of two
  moves the field to the lane's top, and USHR and AND leave `y · 2¹⁵⁻ᵈ`, of which SQRDMULH by `q`
  is `Decompress_d(y)`.

The stores of an iteration overlap and end at its last byte. The code uses `v0`–`v7` and
`v16`–`v31`, none of the registers the procedure call standard preserves.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.VecCodec

open VG VG.AArch64

/-- How much of a vector is loaded or stored: all of it, or its low word, through `w9`. -/
inductive Part | q | s
  deriving DecidableEq

/-- The bytes of a `Part`. -/
def Part.bytes : Part → Nat
  | .q => 16
  | .s => 4

/-- `v` and the bytes at `[b, #off]`, whose address goes through `x9` if `off` is not a multiple of
16, as the offsets that `LDR` and `STR` scale are. -/
structure Access where
  v : VReg
  b : Reg
  off : Nat
  part : Part := .q

def Access.load (a : Access) : List Instr :=
  match a.part with
  | .q => if a.off % 16 = 0 then [.ldrq a.v a.b a.off] else [.addImm .x .x9 a.b a.off, .ldrq a.v .x9 0]
  | .s => [.ldr .w .x9 a.b a.off, .vop (.dup .s4 a.v .x9)]

def Access.store (a : Access) : List Instr :=
  match a.part with
  | .q => if a.off % 16 = 0 then [.strq a.v a.b a.off] else [.addImm .x .x9 a.b a.off, .strq a.v .x9 0]
  | .s => [.umov .w .x9 a.v 0, .str .w .x9 a.b a.off]

/-- `n` iterations of the loads, `ops` and the stores, after which each pointer advances by
its step, with the constants `consts` in registers. -/
structure Codec where
  n : Nat
  consts : List (VReg × Nat)
  loads : List Access
  ops : List VOp
  stores : List Access
  steps : List (Reg × Nat)

/-- The 128-bit constant `c` in `v`, through `x9`. -/
def vecImm (v : VReg) (c : Nat) : List Instr :=
  let lo := c % 2 ^ 64
  let hi := c / 2 ^ 64
  movImm .x9 (BitVec.ofNat 64 lo) ++ .vop (.dup .d2 v .x9) ::
    if lo = hi then [] else movImm .x9 (BitVec.ofNat 64 hi) ++ [.vop (.ins .d2 v 1 .x9)]

def Codec.setup (c : Codec) : List Instr :=
  c.consts.flatMap (fun p => vecImm p.1 p.2) ++ [.movz .x .x11 (BitVec.ofNat 16 c.n) 0]

def Codec.body (c : Codec) : List Instr :=
  c.loads.flatMap Access.load ++ (c.ops.map .vop ++ (c.stores.flatMap Access.store ++
    (c.steps.map (fun p => .addImm .x p.1 p.1 p.2) ++ [.subImm .x .x11 .x11 1])))

def Codec.code (c : Codec) : Prog isa :=
  .seq (.block c.setup) (.loop (.block c.body) (.nonzero .x .x11))

/-! ## Constants -/

/-- The number whose digits of `w` bits are `xs`. -/
def lanes (w : Nat) (xs : List Nat) : Nat := xs.foldr (fun x a => x + 2 ^ w * a) 0

/-- `x` in every halfword. -/
def halves (x : Nat) : Nat := lanes 16 (List.replicate 8 x)

/-! ## Compression -/

/-- `Compress_d` of the lanes of `x`, signed, from `-q` to 8010, in `t`, plus a multiple of `2ᵈ`, through
`u`. -/
def cmpHi (d : Nat) (x t u : VReg) : List VOp :=
  [.add .h8 t x x, .add .h8 t t t, .mulH .sqdmulh t t .v16, .shift .sshr .h8 t t (13 - d),
   .shift .shl .h8 u x d, .sub .h8 u .v19 u, .mulH .mla u t .v17,
   .shift .usra .h8 t u 15]

def cmpHiConsts : List (VReg × Nat) :=
  [(.v16, halves 20158), (.v17, halves 3329), (.v19, halves 1664)]

/-- `Compress_d` of the lanes of `x`, signed, from `-2 q` to 4681 for `d` 4 and to 8010 for `d` 1, in `t`,
plus a multiple of `2ᵈ`. -/
def cmpLo (d : Nat) (x t : VReg) : List VOp :=
  [.mulH .sqdmulh t x .v16, .add .h8 t t .v18, .shift .ushr .h8 t t (11 - d)]

def cmpLoConsts (d : Nat) : List (VReg × Nat) :=
  [(.v16, halves 20159), (.v18, halves (2 ^ (10 - d)))]

/-- Neighbours of `v`'s lanes, each with `b` bits at its top, joined: `2 b` bits at the top of
the lanes twice as large. -/
def join (v t : VReg) : VArr → Nat → List VOp
  | .b16, b => [.perm .trn1 .b16 t v v, .shift .sri .h8 v t b]
  | .h8, b => [.perm .trn1 .h8 t v v, .shift .sri .s4 v t b]
  | .s4, b => [.perm .trn1 .s4 t v v, .shift .sri .d2 v t b]
  | .d2, _ => []

/-- The low `d` bits of the halfwords of `v`, four of them at the top of each doubleword. -/
def packH (d : Nat) (v t : VReg) : List VOp :=
  .shift .shl .h8 v v (16 - d) :: join v t .h8 d ++ join v t .s4 (2 * d)

/-- The low `d` bits of the halfwords of `x` and `y`, eight of them at the top of each doubleword
of `v`. -/
def packB (d : Nat) (v x y t : VReg) : List VOp :=
  .perm .uzp1 .b16 v x y :: .shift .shl .b16 v v (8 - d) ::
    join v t .b16 d ++ join v t .h8 (2 * d) ++ join v t .s4 (4 * d)

/-- The five top bytes of each of four doublewords. -/
def top5 : List Nat := [3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31]

/-- Eight bytes of the first register, then the top three of the second, for each doubleword. -/
def top11 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31]

/-- The three low bytes of each of eight words. -/
def low3 : List Nat :=
  [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30]

/-- The constants that pick the first 16 bytes of `xs` and its last 16. -/
def pickConsts (xs : List Nat) : List (VReg × Nat) :=
  [(.v20, lanes 8 (xs.take 16)), (.v21, lanes 8 (xs.drop (xs.length - 16)))]

/-- The bytes of `v` and the register after it picked by `pickConsts`. -/
def pick (v : VReg) : List VOp := [.tblN false 2 .v0 v .v20, .tblN false 2 .v1 v .v21]

/-- The vectors `vs` and as many times 16 bytes from `b`. -/
def vectors (b : Reg) (vs : List VReg) : List Access :=
  (List.range vs.length).map fun j => ⟨vs.getD j .v0, b, 16 * j, .q⟩

/-- The loads of `n ≤ 4` vectors of each of two polynomials. -/
def loads2 (n : Nat) : List Access :=
  vectors .x0 ([.v0, .v1, .v2, .v3].take n) ++ vectors .x1 ([.v4, .v5, .v6, .v7].take n)

/-- The sums of the vectors of `loads2`. -/
def sums (n : Nat) : List VOp :=
  [.add .h8 .v0 .v0 .v4, .add .h8 .v1 .v1 .v5, .add .h8 .v2 .v2 .v6, .add .h8 .v3 .v3 .v7].take n

/-- The codec that writes `nb` bytes at `x2` for the `n` vectors of `loads2`. -/
def encoder (n nb : Nat) (consts : List (VReg × Nat)) (ops : List VOp) (stores : List Access) : Codec :=
  { n := 32 / n, consts, loads := loads2 n, ops, stores, steps := [(.x0, 16 * n), (.x1, 16 * n), (.x2, nb)] }

/-- The stores of `pick`'s vectors, of `nb` bytes. -/
def pickStores (b : Reg) (nb : Nat) : List Access := [⟨.v0, b, 0, .q⟩, ⟨.v1, b, nb - 16, .q⟩]

def cmpHi2 (d : Nat) : List VOp := cmpHi d .v0 .v22 .v24 ++ cmpHi d .v1 .v23 .v25

def addCompress10 : Codec := encoder 2 20 (cmpHiConsts ++ pickConsts top5)
  (sums 2 ++ cmpHi2 10 ++ (packH 10 .v22 .v24 ++ packH 10 .v23 .v24 ++ pick .v22)) (pickStores .x2 20)

/-- Two groups of 44 bits at the top of the doublewords of `v22`, and of `v23`: each register's
second group after its first, in `v26` and the top of `v27`. -/
def merge11 : List VOp :=
  [.perm .uzp1 .d2 .v24 .v22 .v23, .perm .uzp2 .d2 .v27 .v22 .v23, .shift .shl .d2 .v26 .v27 24,
   .shift .sri .d2 .v26 .v24 20]

def addCompress11 : Codec := encoder 2 22 (cmpHiConsts ++ pickConsts top11)
  (sums 2 ++ cmpHi2 11 ++ (packH 11 .v22 .v24 ++ packH 11 .v23 .v24 ++ merge11 ++ pick .v26))
  (pickStores .x2 22)

def addCompress5 : Codec := encoder 4 20 (cmpHiConsts ++ pickConsts top5)
  (sums 4 ++ (cmpHi2 5 ++ cmpHi 5 .v2 .v24 .v26 ++ cmpHi 5 .v3 .v25 .v26) ++
    (packB 5 .v22 .v22 .v23 .v26 ++ packB 5 .v23 .v24 .v25 .v26 ++ pick .v22)) (pickStores .x2 20)

def cmpLo4 (d : Nat) : List VOp :=
  cmpLo d .v0 .v22 ++ cmpLo d .v1 .v23 ++ cmpLo d .v2 .v24 ++ cmpLo d .v3 .v25

/-- `q` subtracted from the vectors of the first polynomial, from `v17`. -/
def subQ : List VOp :=
  [.sub .h8 .v0 .v0 .v17, .sub .h8 .v1 .v1 .v17, .sub .h8 .v2 .v2 .v17, .sub .h8 .v3 .v3 .v17]

def addCompress4 : Codec := encoder 4 16 (cmpLoConsts 4 ++ [(.v17, halves 3329)])
  (sums 4 ++ subQ ++ cmpLo4 4 ++ [.perm .uzp1 .b16 .v22 .v22 .v23, .perm .uzp1 .b16 .v24 .v24 .v25,
    .perm .uzp1 .b16 .v0 .v22 .v24, .perm .uzp2 .b16 .v1 .v22 .v24, .shift .sli .b16 .v0 .v1 4])
  [⟨.v0, .x2, 0, .q⟩]

/-- `ByteEncode_d(Compress_d(f + g))` of the polynomials at `x0` and `x1` into `x2`, for `d` in 4, 5, 10
and 11. -/
def addCompress : Nat → Codec
  | 4 => addCompress4
  | 5 => addCompress5
  | 10 => addCompress10
  | _ => addCompress11

/-- `x - y` for the vectors `x` and `y` of `loads2`. -/
def diffs : List VOp :=
  [.sub .h8 .v0 .v0 .v4, .sub .h8 .v1 .v1 .v5, .sub .h8 .v2 .v2 .v6, .sub .h8 .v3 .v3 .v7]

def subCompress1 : Codec := encoder 4 4 (cmpLoConsts 1 ++ [(.v20, lanes 8 [7, 15, 23, 31])])
  (diffs ++ cmpLo4 1 ++ (packB 1 .v22 .v22 .v23 .v26 ++ packB 1 .v23 .v24 .v25 .v26 ++
    [.tblN false 2 .v0 .v22 .v20])) [⟨.v0, .x2, 0, .s⟩]

/-- The least residues of the lanes of `x`, signed and at most `8 q` in absolute value, through `t`. -/
def canon (x t : VReg) : List VOp :=
  [.mulH .sqrdmulh t x .v16, .shift .sshr .h8 t t 11, .mulH .mls x t .v17]

/-- `ByteEncode₁₂` of the polynomial at `x0`, whose coefficients are signed, into `x1`. -/
def encode12 : Codec :=
  { n := 8, consts := pickConsts low3 ++ [(.v16, halves 20159), (.v17, halves 3329)], loads := vectors .x0 [.v0, .v1, .v2, .v3]
    ops := (canon .v0 .v4 ++ canon .v1 .v5 ++ canon .v2 .v6 ++ canon .v3 .v7) ++
      [.shift .ushr .s4 .v4 .v0 16, .shift .ushr .s4 .v5 .v1 16, .shift .ushr .s4 .v6 .v2 16, .shift .ushr .s4 .v7 .v3 16,
       .shift .sli .s4 .v0 .v4 12, .shift .sli .s4 .v1 .v5 12, .shift .sli .s4 .v2 .v6 12, .shift .sli .s4 .v3 .v7 12,
       .tblN false 2 .v4 .v0 .v20, .tblN false 2 .v5 .v0 .v21, .tblN false 2 .v6 .v2 .v20, .tblN false 2 .v7 .v2 .v21]
    stores := [⟨.v4, .x1, 0, .q⟩, ⟨.v5, .x1, 8, .q⟩, ⟨.v6, .x1, 24, .q⟩, ⟨.v7, .x1, 32, .q⟩], steps := [(.x0, 64), (.x1, 48)] }

/-! ## Decompression -/

/-- The bytes that hold the fields of `d ≤ 10` bits of eight lanes, the first field at byte `b`. -/
def fieldBytes (d b : Nat) : Nat :=
  lanes 8 ((List.range 8).flatMap fun l => [b + d * l / 8, b + d * l / 8 + 1])

/-- The multipliers that move the fields of `fieldBytes` to the top of their lanes. -/
def fieldMul (d : Nat) : Nat := lanes 16 ((List.range 8).map fun l => 2 ^ (16 - d - d * l % 8))

/-- The fields at the top of the lanes of `v`, moved to the bits that hold `y · 2¹⁵⁻ᵈ`. -/
def field (v : VReg) : List VOp := [.shift .ushr .h8 v v 1, .logic .and v v .v17]

/-- Eight fields of `d ≤ 10` bits from `s`, whose bytes `m` picks, in `v`. -/
def fields (v s m : VReg) : List VOp := .tbl v s m :: .mulH .mul v v .v16 :: field v

/-- `Decompress_d` of the fields in `vs`. -/
def scale (vs : List VReg) : List VOp := vs.map fun v => .mulH .sqrdmulh v v .v18

def fieldConsts (d : Nat) : List (VReg × Nat) :=
  [(.v17, halves ((2 ^ d - 1) * 2 ^ (15 - d))), (.v18, halves 3329)]

/-- The codec that writes `n` vectors at `x1` for the `nb` bytes at `x0`. -/
def decoder (n nb : Nat) (consts : List (VReg × Nat)) (loads : List Access) (ops : List VOp) : Codec :=
  { n := 32 / n, consts, loads, ops
    stores := vectors .x1 ([.v0, .v1, .v2, .v3].take n)
    steps := [(.x0, nb), (.x1, 16 * n)] }

def fields4 : List VOp :=
  fields .v0 .v4 .v20 ++ fields .v1 .v4 .v21 ++ fields .v2 .v4 .v22

def decompress1 : Codec := decoder 4 4
  (fieldConsts 1 ++ [(.v16, fieldMul 1), (.v20, fieldBytes 1 0), (.v21, fieldBytes 1 1), (.v22, fieldBytes 1 2),
    (.v23, fieldBytes 1 3)]) [⟨.v4, .x0, 0, .s⟩] (fields4 ++ fields .v3 .v4 .v23 ++ scale [.v0, .v1, .v2, .v3])

def decompress4 : Codec := decoder 4 16
  (fieldConsts 4 ++ [(.v16, fieldMul 4), (.v20, fieldBytes 4 0), (.v21, fieldBytes 4 4), (.v22, fieldBytes 4 8),
    (.v23, fieldBytes 4 12)]) [⟨.v4, .x0, 0, .q⟩] (fields4 ++ fields .v3 .v4 .v23 ++ scale [.v0, .v1, .v2, .v3])

def decompress5 : Codec := decoder 4 20
  (fieldConsts 5 ++ [(.v16, fieldMul 5), (.v20, fieldBytes 5 0), (.v21, fieldBytes 5 5), (.v22, fieldBytes 5 10),
    (.v23, fieldBytes 5 11)]) [⟨.v4, .x0, 0, .q⟩, ⟨.v5, .x0, 4, .q⟩] (fields4 ++ fields .v3 .v5 .v23 ++ scale [.v0, .v1, .v2, .v3])

def decompress10 : Codec := decoder 2 20
  (fieldConsts 10 ++ [(.v16, fieldMul 10), (.v20, fieldBytes 10 0), (.v21, fieldBytes 10 6)])
  [⟨.v4, .x0, 0, .q⟩, ⟨.v5, .x0, 4, .q⟩] (fields .v0 .v4 .v20 ++ fields .v1 .v5 .v21 ++ scale [.v0, .v1])

/-- The bytes that hold the fields `4 h … 4 h + 3` of 11 bits, in four words, the first field of the
eight at byte `b`. -/
def fieldBytes11 (b h : Nat) : Nat :=
  lanes 8 ((List.range 4).flatMap fun l =>
    let p := b + 11 * (4 * h + l) / 8
    [p, p + 1, p + 2, 255])

/-- The multipliers that move them to the top of their words. -/
def fieldMul11 (h : Nat) : Nat := lanes 32 ((List.range 4).map fun l => 2 ^ (21 - 11 * (4 * h + l) % 8))

/-- Eight fields of 11 bits from `s`, whose bytes `m` and `m'` pick, in `v`, through `t`. -/
def fields11 (v t s m m' : VReg) : List VOp :=
  [.tbl v s m, .tbl t s m', .mul v v .v16, .mul t t .v19, .perm .uzp2 .h8 v v t] ++ field v

def decompress11 : Codec := decoder 2 22
  (fieldConsts 11 ++ [(.v16, fieldMul11 0), (.v19, fieldMul11 1), (.v20, fieldBytes11 0 0), (.v21, fieldBytes11 0 1),
    (.v22, fieldBytes11 5 0), (.v23, fieldBytes11 5 1)])
  [⟨.v4, .x0, 0, .q⟩, ⟨.v5, .x0, 6, .q⟩] (fields11 .v0 .v2 .v4 .v20 .v21 ++ fields11 .v1 .v2 .v5 .v22 .v23 ++
    scale [.v0, .v1])

/-- `Decompress_d(ByteDecode_d(B))` of the bytes at `x0` into `x1`, for `d` in 1, 4, 5, 10 and 11. -/
def decompress : Nat → Codec
  | 1 => decompress1
  | 4 => decompress4
  | 5 => decompress5
  | 10 => decompress10
  | _ => decompress11

/-- The bytes of eight fields of 12 bits, from byte `b`: each pair's middle byte in both lanes. -/
def fieldBytes12 (b : Nat) : Nat :=
  lanes 8 ((List.range 4).flatMap fun l => [b + 3 * l, b + 3 * l + 1, b + 3 * l + 1, b + 3 * l + 2])

/-- Eight fields of 12 bits from `s` into `t`. -/
def split12 (v t s m : VReg) : List VOp := [.tbl v s m, .shift .ushr .h8 t v 4, .bsel .bit t v .v16]

/-- The lanes of `t`, less than `2 q`, modulo `q` in `v`. -/
def reduce1 (v t : VReg) : List VOp := [.cmp .hs .h8 v t .v17, .logic .and v v .v17, .sub .h8 v t v]

/-- `ByteDecode₁₂` of the 384 bytes at `x0` into `x1`. -/
def decode12 : Codec := decoder 2 24
  [(.v16, lanes 16 [4095, 0, 4095, 0, 4095, 0, 4095, 0]), (.v17, halves 3329), (.v20, fieldBytes12 0),
    (.v21, fieldBytes12 4)] [⟨.v4, .x0, 0, .q⟩, ⟨.v5, .x0, 8, .q⟩]
  (split12 .v0 .v22 .v4 .v20 ++ split12 .v1 .v23 .v5 .v21 ++ (reduce1 .v0 .v22 ++ reduce1 .v1 .v23))

end VG.Impl.MlKem.AArch64.VecCodec
