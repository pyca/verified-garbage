module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384HCombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Avx2N

/-!
# P-384 on x86-64 with AVX2: multiples of the generator by a signed comb of four rounds

`[k]G` for a secret `k`, with elements of eight limbs of 48 bits, from Hamburg's signed comb's table
(`VG_P384_HCOMB64`: 16 combs of 6 teeth 4 bits apart, 32 entries each, `(x, y)` as they are) for
`B = k + (2^384 - 1 - n) / 2`. Digit `16 r + c` is comb `c`'s in round `r`: the table of `B`'s bits at `TB` is followed by
its bits from the second, the third and the fourth on, so that each round is read as round 0.

Two accumulators (`[ZZ, ZZZ, Y, X]`, in slots `SA` and `SB`) take the digits of two rounds, one each, in two phases: rounds
2 and 3, then, after each is doubled twice (`dbl2`), rounds 0 and 1. A step adds comb `j`'s entry of each, in five products
of four, the second a square, both additions' products side by side (`step`, `tail`). After the second phase, the second
accumulator is doubled (`dbl3`) and added to the first (`P384HCombAvx2.lean`'s `sum`): the result is
`R₀ + 2 R₁ + 4 R₂ + 8 R₃` for the rounds' sums `R_r`. The products are `mul4n` and `sqr4n` (`P384Avx2N.lean`). No addition
is of a point to itself or its negative but the last, for `k₁` and `n - k₁` only (`P384HComb.lean`), whose results the code
that calls the comb sets.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Avx2.HComb4

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384.Avx2 (ld st add sub mv yr bin)
open VG.Impl.Fe48.X86_64.P384.Comb (RX RY RZ DX KS)
open VG.Impl.Fe48.X86_64.P384.HComb (TB c0)

/-! ## Instructions -/

def pm (d a o : Nat) : Instr := .vop (.vpermq (yr d) (yr a) (BitVec.ofNat 8 o))
def bd (d a b o : Nat) : Instr := .vop (.vpblendd .l256 (yr d) (yr a) (yr b) (BitVec.ofNat 8 o))
/-- The quadwords of each half in the other order. -/
def sw (d a : Nat) : Instr := .vop (.vpshufd .l256 (yr d) (yr a) 78)
def bc2 (d : Nat) (m : MemOp) : Instr := .vbroadcasti128 (yr d) m
def bq (d : Nat) (m : MemOp) : Instr := .vpbroadcastqLoad (yr d) m
def zx (d : Nat) : Instr := bin .vpxor d d d

/-! ## The working space

That of `P384HCombAvx2.lean`, with the table of bits at `TB` (1536 bytes, to 7808), the slots `U0` to `U3` from 4096, and
`1` in lane 0 of the slot at `ONE`. -/

def KC : Nat := 3296
def EN : Nat := 3648
def KD : Nat := 3776
def ONE : Nat := 5120
def YS : Nat := 992
def SE : Nat := 2240
def SA : Nat := 2496
def SB : Nat := 2752
def ST : Nat := 3008
def U0 : Nat := 4096
def U1 : Nat := 4352
def U2 : Nat := 4608
def U3 : Nat := 4864

/-- Limb `i` of slot `o`. -/
def sl (o i : Nat) : MemOp := at_ .rdi (o + 32 * i)

/-- Lane `k` of limb `i` of slot `o`. -/
def lq (o i k : Nat) : MemOp := at_ .rdi (o + 32 * i + 8 * k)

/-! ## The entries -/

/-- The teeth: the signed comb's of four rounds, with the table of bits at `TB`, read as round 0 for each round. -/
def K4 : TCombCfg := { Ecdsa.X86_64.p384x.combCfgHJ Ecdsa.X86_64.p384h4 with bits := TB }

/-- `rdx` at the table of comb `rbx mod 16`. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .alu .and .rax (.imm 15), .mov32 .rcx (.imm 3072), .mul .rcx, .leaSym .rdx "VG_P384_HCOMB64", .alu .add .rdx (.reg .rax)]

/-! ### The selection from the tables stored by columns

Comb `c`'s table is 12 columns of 32 quadwords, column `j` word `j` of each entry, entry `e` at `3072 c + 256 j + 8 e`.
With `r8 = e + 1`: the masks of the entries `4 g + k` (`ymm g`, quadword `k`), then for each 4 columns the quadwords of
entry `e` under the masks (`ymm8` to `ymm11`), each moved to every quadword (`vpermd` by `ymm13`, quadword `e mod 4`)
and blended into one row at `EN`. -/

/-- `r8` in every doubleword of `ymm13`, 4 in `ymm12`, and the doublewords `1, 1, 2, 2, 3, 3, 4, 4` in `ymm14`. -/
def t4Pre : List Instr :=
  [.vop (.vmovq .xmm13 .r8), .vop (.vpbroadcastd .l256 .xmm13 .xmm13), .mov32 .rcx (.imm 1), .vop (.vmovq .xmm12 .rcx),
    .vop (.vpbroadcastd .l256 .xmm12 .xmm12), .movImm64 .rax 0x100000001, .vop (.vmovq .xmm14 .rax),
    .movImm64 .rax 0x200000002, .vop (.vmovq .xmm9 .rax), .vop (.vbin .vpunpcklqdq .l128 .xmm14 .xmm14 .xmm9),
    .movImm64 .rax 0x300000003, .vop (.vmovq .xmm10 .rax), .movImm64 .rax 0x400000004, .vop (.vmovq .xmm9 .rax),
    .vop (.vbin .vpunpcklqdq .l128 .xmm10 .xmm10 .xmm9), .vop (.vinserti128 .xmm14 .xmm14 .xmm10 1),
    .vop (.vshift .pslld .l256 .xmm12 .xmm12 2)]

/-- The mask of the entries `4 g` to `4 g + 3` into `ymm g`. -/
def t4Mask (g : Nat) : List Instr := [bin .vpcmpeqd g 14 13, bin .vpaddd 14 14 12]

/-- `ymm13` the doublewords `2 k, 2 k + 1` in every quadword, for `k = (r8 - 1) mod 4`. -/
def t4Idx : List Instr :=
  [.mov .rax (.reg .r8), .alu .sub .rax (.imm 1), .alu .and .rax (.imm 3), .alu .add .rax (.reg .rax), .mov .rcx (.reg .rax),
    .alu .add .rcx (.imm 1), .shift .shl .rcx 32, .alu .or .rax (.reg .rcx), .vop (.vmovq .xmm13 .rax),
    .vop (.vpbroadcastq .l256 .xmm13 .xmm13)]

/-- Group `g` of the 4 columns from `4 b`: the entries `4 g` to `4 g + 3` under their mask, into `ymm8` to `ymm11`. -/
def t4Grp (b g : Nat) : List Instr :=
  (List.range 4).flatMap fun j =>
    if g = 0 then [.vbinLoad .vpand .l256 (yr (8 + j)) (yr 0) (tblAt (1024 * b + 256 * j))]
    else [.vbinLoad .vpand .l256 (yr 12) (yr g) (tblAt (1024 * b + 256 * j + 32 * g)), bin .vpor (8 + j) (8 + j) 12]

/-- Columns `4 b` to `4 b + 3` of the entry, into row `b` at `EN`. -/
def t4Blk (b : Nat) : List Instr :=
  (List.range 8).flatMap (t4Grp b) ++
  [.vop (.vpermd (yr 8) (yr 13) (yr 8)), .vop (.vpermd (yr 9) (yr 13) (yr 9)), .vop (.vpermd (yr 10) (yr 13) (yr 10)),
    .vop (.vpermd (yr 11) (yr 13) (yr 11)), .vop (.vpblendd .l256 (yr 14) (yr 8) (yr 9) 12),
    .vop (.vpblendd .l256 (yr 14) (yr 14) (yr 10) 48), .vop (.vpblendd .l256 (yr 14) (yr 14) (yr 11) 192),
    .vmovdquStore .l256 (at_ .rdi (EN + 32 * b)) (yr 14)]

/-- The selection of entry `r8 - 1` of the table at `rdx` into the 12 words at `EN`. -/
def t4Sel : List Instr := t4Pre ++ (List.range 8).flatMap t4Mask ++ t4Idx ++ (List.range 3).flatMap t4Blk

/-! ### The limbs of the entry

The 12 words at `EN` as 8 limbs of 48 bits of `x` and `y`: lane 0 of `ymm11`, `ymm12`, `ymm13` the bytes 0..15,
16..31 and 32..47 of `x`, lane 1 those of `y`; limb `i`, bytes `6 i` to `6 i + 5`, by `vpshufb` with the mask of bytes
`k` to `k + 5` (after `vpalignr` where it spans two registers), into quadword 0 of each lane, then `vpermq` to `(x, y, 0, 0)`,
`y` negated by the sign mask in `r9`. -/

/-- The masks of `vpshufb`: mask `q` at `MK + 32 q` takes bytes `2 q` to `2 q + 5` of each lane into its low quadword. -/
def MK : Nat := 5376

/-- The low quadword of mask `q`: bytes `2 q` to `2 q + 5`, then two bytes of zero. -/
def mkLo (q : Nat) : Nat := (List.range 6).foldr (fun i acc => acc + (2 * q + i) * 256 ^ i) 0 + 0x8080 * 2 ^ 48

/-- The 24 words of the masks. -/
def mkW (j : Nat) : Nat := if j % 2 = 0 then mkLo (j / 4) else 0x8080808080808080

def mkNum : Nat := (List.range 24).foldr (fun j acc => acc + mkW j * 2 ^ (64 * j)) 0

/-- Limb `i` from register `src`, bytes `k` to `k + 5` of its lanes. -/
def cLimb (i src k : Nat) : List Instr :=
  [.vbinLoad .vpshufb .l256 (yr i) (yr src) (at_ .rdi (MK + 16 * k)), .vop (.vpermq (yr i) (yr i) 0xd8), bin .vpxor i i 10,
    bin .vpsubq i i 10]

/-- The 12 words at `EN` as limbs in `ymm0` to `ymm7`, `y` negated where `r9` is all ones. -/
def t4Conv : List Instr :=
  [.vmovdquLoad .l256 (yr 0) (at_ .rdi EN), .vmovdquLoad .l256 (yr 1) (at_ .rdi (EN + 32)),
    .vmovdquLoad .l256 (yr 2) (at_ .rdi (EN + 64)), .vop (.vperm2i128 (yr 11) (yr 0) (yr 1) 0x30),
    .vop (.vperm2i128 (yr 12) (yr 0) (yr 2) 0x21), .vop (.vperm2i128 (yr 13) (yr 1) (yr 2) 0x30), .vop (.vmovq (yr 10) .r9),
    .vop (.vpermq (yr 10) (yr 10) 0x51)] ++
  cLimb 0 11 0 ++ cLimb 1 11 6 ++ ([.vop (.vpalignr .l256 (yr 2) (yr 12) (yr 11) 12)] : List Instr) ++ cLimb 2 2 0 ++
  cLimb 3 12 2 ++ cLimb 4 12 8 ++ ([.vop (.vpalignr .l256 (yr 5) (yr 13) (yr 12) 14)] : List Instr) ++ cLimb 5 5 0 ++
  cLimb 6 13 4 ++ cLimb 7 13 10

/-- The point of digit `63 - rbx` into slot `SE`, as `(x, y, 0, 0)`, negated if its top tooth is clear. -/
def pointCode : List Instr :=
  ([.alu .xor .rbx (.imm 63)] : List Instr) ++ K4.hsignMask 4 0 ++ ([.mov .r9 (.reg .rcx)] : List Instr) ++ K4.hdigit 4 0 ++
    CombAvx2.index ++ table ++ t4Sel ++ t4Conv ++ saveE .avx2 ++ ([.alu .xor .rbx (.imm 63)] : List Instr)

def point : Prog isa := .call "vg_p384_hcomb_point_avx2" (.block pointCode)

/-! ## The step

With `rbx` at `63 - j` for chain A's digit `j` and chain B's `16 + j`: both entries selected, B's to slot `U3` and A's in
slot `SE`, and the products of the madd `U₂ = x ZZ`, `S₂ = y ZZZ`, `P = U₂ - X`, `R = S₂ - Y`, `PP = P²`, `PPP = P PP`,
`Q = X PP`, `X' = R² - PPP - 2 Q`, `Y' = R (Q - X') - Y PPP`, `ZZ' = ZZ PP`, `ZZZ' = ZZZ PPP`, of both. -/

/-- Chain B's entry, from slot `SE` to slot `U3`. -/
def copyB : List Instr := (List.range 8).flatMap fun i => [ld 8 (sl SE i), st (sl U3 i) 8]

/-- `[ZZ_A, ZZZ_A, ZZ_B, ZZZ_B]` by `[x_A, y_A, x_B, y_B]`. -/
def g0 : List Instr := (List.range 8).flatMap fun i =>
  [ld 8 (sl SE i), bc2 15 (sl U3 i), bd 9 8 15 240, st (sl YS i) 9, ld 10 (sl SA i), bc2 15 (sl SB i), bd i 10 15 240]

/-- After `[U₂_A, S₂_A, U₂_B, S₂_B]`: `[P_A, R_A, P_B, R_B]` to slot `ST`, and squared. -/
def g1 : List Instr := (List.range 8).flatMap fun i =>
  [bc2 8 (sl (SA + 16) i), ld 15 (sl SB i), bd 8 8 15 240, sw 8 8, sub i i 8, st (sl ST i) i]

/-- After `[PP_A, RR_A, PP_B, RR_B]`, to slot `U0`: `[P_A, X_A, ZZ_A, P_B]` by `[PP_A, PP_A, PP_A, PP_B]`. -/
def g2 : List Instr := (List.range 8).flatMap fun i =>
  [st (sl U0 i) i, pm 8 i 128, st (sl YS i) 8, ld 15 (sl SA i), pm 9 15 12, ld 15 (sl ST i), pm 10 15 128, bd i 10 9 60]

/-- After `[PPP_A, Q_A, ZZ'_A, PPP_B]`, to slot `U1`: chain A's `X'` and `Q - X'` with its `ZZ'` into slot `SA`, and
`[X_B, ZZ_B, ZZZ_A, Y_A]` by `[PP_B, PP_B, PPP_A, PPP_A]`. -/
def g3 : List Instr := (List.range 8).flatMap fun i =>
  [st (sl U1 i) i, pm 8 i 85, pm 9 i 0, bq 10 (lq U0 i 1), sub 10 10 9, sub 10 10 8, sub 10 10 8, sub 11 8 10, bq 12 (lq U0 i 2),
    bd 12 12 9 240, st (sl YS i) 12, ld 15 (sl SB i), pm 13 15 3, ld 15 (sl SA i), pm 14 15 144, pm 9 i 170, bd 9 9 11 12,
    bd 9 9 10 192, st (sl SA i) 9, bd i 13 14 240]

/-- After `[Q_B, ZZ'_B, ZZZ'_A, Y PPP_A]`: chain B's `X'` and `ZZ'` into slot `SB`, chain A's `ZZZ'` and `Y PPP` into slot
`SA`, and `[R_A, ZZZ_B, Y_B, R_B]` by `[Q_A - X'_A, PPP_B, PPP_B, Q_B - X'_B]`. -/
def g4 : List Instr := (List.range 8).flatMap fun i =>
  [bq 10 (lq U0 i 3), bq 9 (lq U1 i 3), pm 8 i 0, sub 10 10 9, sub 10 10 8, sub 10 10 8, sub 11 8 10, ld 15 (sl ST i), pm 12 15 193,
    ld 15 (sl SB i), bd 12 12 15 60, bq 13 (lq SA i 1), bd 13 9 13 3, bd 13 13 11 192, st (sl YS i) 13, pm 14 i 85, bd 14 14 10 192,
    st (sl SB i) 14, pm 8 i 56, ld 15 (sl SA i), bd 8 8 15 195, st (sl SA i) 8, mv i 12]

/-- After `[R (Q - X')_A, ZZZ'_B, Y PPP_B, R (Q - X')_B]`: both `Y'` into slots `SA` and `SB`. -/
def g5 : List Instr := (List.range 8).flatMap fun i =>
  [ld 8 (sl SA i), pm 9 i 0, sub 9 9 8, bd 8 8 9 48, st (sl SA i) 8, pm 10 i 255, sub 10 10 i, bd 10 i 10 48, ld 15 (sl SB i),
    bd 10 10 15 195, st (sl SB i) 10]

/-- The step's products from its second. -/
def tailG : Prog isa :=
  .seq (.block g1) <| .seq sqr4n <| .seq (.block g2) <| .seq mul4n <| .seq (.block g3) <| .seq mul4n <| .seq (.block g4) <| .seq mul4n (.block g5)

/-- And `rbx` down by one. -/
def tailB : Prog isa := .seq tailG (.block [.alu .sub .rbx (.imm 1)])

def step : Prog isa := .call "vg_p384_hcomb4_step_avx2" <|
  .seq (.block [.alu .sub .rbx (.imm 16)]) <| .seq point <| .seq (.block [.alu .add .rbx (.imm 16)]) <| .seq (.block copyB) <|
  .seq point <| .seq (.block g0) <| .seq mul4n tailB

/-! ## The first entries -/

/-- The accumulator `[1, 1, y, x]` into slot `o`, from the entry in slot `SE`. -/
def acc (o : Nat) : List Instr := (List.range 8).flatMap fun i =>
  [ld 15 (sl SE i), pm 8 15 16, bq 9 (lq ONE i 0), bd 8 8 9 15, st (sl o i) 8]

/-- The first phase's first entries (digits 48 and 32) as the accumulators, with `ZZ = ZZZ = 1`, and its second (digits
49 and 33) added by a step. -/
def start : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 15)] : List Instr)) <| .seq point <| .seq (.block (acc SB ++ ([.mov32 .rbx (.imm 31)] : List Instr))) <|
  .seq point <| .seq (.block (acc SA ++ ([.mov32 .rbx (.imm 30)] : List Instr))) step

/-! ## The doublings

`U = 2 Y`, `V = U²`, `W = U V`, `S = X V`, `M = 3 (X - ZZ) (X + ZZ)`: `X' = M² - 2 S`, `Y' = M (S - X') - W Y`, `ZZ' = V ZZ`,
`ZZZ' = W ZZZ`. -/

/-- `[ZZ_A, 2 Y_A, ZZ_B, 2 Y_B]` by `[1, 2 Y_A, 1, 2 Y_B]`. -/
def d0 : List Instr := zx 15 :: (List.range 8).flatMap fun i =>
  [ld 9 (sl SA i), ld 10 (sl SB i), pm 9 9 136, pm 10 10 136, bd 9 9 10 240, add 10 9 9, mv i 9, bd i i 10 204,
    bq 8 (lq ONE i 0), bd 8 8 10 204, st (sl YS i) 8]

/-- After `[ZZ_A, V_A, ZZ_B, V_B]`, to slot `U0`: chain A's `[X - ZZ, X, 2 Y, V]` by `[X + ZZ, V, V, ZZ]`. -/
def d1 : List Instr := zx 15 :: (List.range 8).flatMap fun i =>
  [st (sl U0 i) i, ld 9 (sl SA i), pm 10 i 0, pm 8 i 85, pm i 9 255, sub 11 i 10, add 10 10 i, add 12 9 9, pm 13 9 0, bd i i 11 3,
    bd i i 12 48, bd i i 8 192, bd 8 8 10 3, bd 8 8 13 192, st (sl YS i) 8]

/-- After chain A's `[M / 3, S, W, ZZ']`, to slot `U1`: chain B's. -/
def d2 : List Instr := zx 15 :: (List.range 8).flatMap fun i =>
  [st (sl U1 i) i, ld 14 (sl U0 i), pm 14 14 238, ld 9 (sl SB i), pm 10 14 0, pm 8 14 85, pm i 9 255, sub 11 i 10, add 10 10 i,
    add 12 9 9, pm 13 9 0, bd i i 11 3, bd i i 12 48, bd i i 8 192, bd 8 8 10 3, bd 8 8 13 192, st (sl YS i) 8]

/-- After chain B's `[M / 3, S, W, ZZ']`, to slot `U2`: both `M`, to slot `SE`, and `[M_A, M_B, W_A, W_B]` by
`[M_A, M_B, ZZZ_A, ZZZ_B]`. -/
def d3 : List Instr := zx 15 :: (List.range 8).flatMap fun i =>
  [st (sl U2 i) i, ld 9 (sl U1 i), add 10 9 9, add 10 10 9, add 11 i i, add 11 11 i, pm 10 10 0, pm 11 11 0, bd 10 10 11 204,
    st (sl SE i) 10, pm 12 9 170, pm 13 i 170, bd 12 12 13 204, mv i 10, bd i i 12 240, ld 12 (sl SA i), pm 12 12 85, ld 13 (sl SB i),
    pm 13 13 85, bd 12 12 13 204, mv 8 10, bd 8 8 12 240, st (sl YS i) 8]

/-- After `[M_A², M_B², ZZZ'_A, ZZZ'_B]`: both `[ZZ', ZZZ', S - X', X']` into slots `SA` and `SB`, and `[W_A, W_B, M_A, M_B]` by
`[Y_A, Y_B, S_A - X'_A, S_B - X'_B]`. -/
def d4 : List Instr := zx 15 :: (List.range 8).flatMap fun i =>
  [ld 9 (sl U1 i), ld 10 (sl U2 i), pm 11 9 85, pm 12 10 85, bd 11 11 12 204, pm 12 i 68, sub 12 12 11, sub 12 12 11, sub 11 11 12,
    ld 13 (sl SA i), pm 14 9 255, bd 13 13 14 3, pm 14 i 170, bd 13 13 14 12, pm 14 12 0, bd 13 13 14 192, st (sl SA i) 13, pm 8 13 170,
    ld 13 (sl SB i), pm 14 10 255, bd 13 13 14 3, pm 14 i 255, bd 13 13 14 12, pm 14 12 85, bd 13 13 14 192, st (sl SB i) 13,
    pm 14 13 170, bd 8 8 14 204, bd 8 8 11 240, pm 13 9 170, pm 14 10 170, bd 13 13 14 204, ld 14 (sl SE i), bd 13 13 14 240, mv i 13,
    st (sl YS i) 8]

/-- After `[W Y_A, W Y_B, M (S - X')_A, M (S - X')_B]`: both `Y'`. -/
def d5 : List Instr := zx 15 :: (List.range 8).flatMap fun i =>
  [pm 9 i 238, sub 9 9 i, ld 10 (sl SA i), pm 11 9 0, bd 10 10 11 48, st (sl SA i) 10, ld 10 (sl SB i), pm 11 9 85, bd 10 10 11 48,
    st (sl SB i) 10]

/-- Both accumulators doubled. -/
def dbl2 : Prog isa := .call "vg_p384_hcomb4_dbl2_avx2" <|
  .seq (.block d0) <| .seq mul4n <| .seq (.block d1) <| .seq mul4n <| .seq (.block d2) <| .seq mul4n <| .seq (.block d3) <|
  .seq mul4n <| .seq (.block d4) <| .seq mul4n (.block d5)

/-- `[2 Y, X - ZZ, 2 Y, 2 X]` by `[2 Y, X + ZZ, 2 Y, 2 X]`, of slot `SB`. -/
def q0 : List Instr := (List.range 8).flatMap fun i =>
  [ld 9 (sl SB i), pm 10 9 238, pm 11 9 0, add 12 10 10, sub 13 10 11, add 14 10 11, mv i 12, bd i i 13 12, mv 8 12, bd 8 8 14 12,
    st (sl YS i) 8]

/-- After `[V, M / 3, _, _]`: `M` to slot `SE`, and `[X, 2 Y, ZZ, M]` by `[V, V, V, M]`. -/
def q1 : List Instr := (List.range 8).flatMap fun i =>
  [add 9 i i, add 9 9 i, pm 9 9 85, st (sl SE i) 9, ld 10 (sl SB i), pm 11 10 15, pm 12 10 170, add 12 12 12, bd 11 11 12 12,
    bd 11 11 9 192, pm 8 i 0, bd 8 8 9 192, mv i 11, st (sl YS i) 8]

/-- After `[S, W, ZZ', M²]`, to slot `ST`: `X'` and `ZZ'` into slot `SB`, and `[W, W, M, W]` by `[ZZZ, Y, S - X', ZZZ]`. -/
def q2 : List Instr := (List.range 8).flatMap fun i =>
  [st (sl ST i) i, pm 9 i 0, pm 10 i 255, sub 10 10 9, sub 10 10 9, sub 11 9 10, ld 12 (sl SB i), pm 13 i 170, bd 12 12 13 3,
    bd 12 12 10 192, st (sl SB i) 12, pm 13 i 85, ld 14 (sl SE i), bd 13 13 14 48, pm 8 12 89, bd 8 8 11 48, mv i 13, st (sl YS i) 8]

/-- After `[ZZZ', W Y, M (S - X'), _]`: `ZZZ'` and `Y'` into slot `SB`. -/
def q3 : List Instr := (List.range 8).flatMap fun i =>
  [pm 9 i 170, sub 9 9 i, pm 9 9 85, ld 10 (sl SB i), pm 11 i 0, bd 10 10 11 12, bd 10 10 9 48, st (sl SB i) 10]

/-- The second accumulator doubled. -/
def dbl3 : Prog isa :=
  .seq (.block q0) <| .seq mul4n <| .seq (.block q1) <| .seq mul4n <| .seq (.block q2) <| .seq mul4n (.block q3)

/-! ## The comb -/

/-- `1` in lane 0 of the slot at `ONE`, and zeros in its other words. -/
def one : List Instr := setConst 32 ONE 1

/-- `1` as the second factors. -/
def riO : List Instr := (List.range 8).flatMap fun i => [bq 8 (lq ONE i 0), st (sl YS i) 8]

/-- The sum of the accumulators, `P384HCombAvx2.lean`'s with `ρ = 1`. -/
def sum : Prog isa :=
  .seq (.seq (.block (HComb.sum0 8 SLOTS)) <| .seq mul4n <| .seq (.block (HComb.sum1 8 SLOTS)) mul4n) <| .seq (.block riO) <|
  .seq (.block (HComb.sum2 8 SLOTS)) <| .seq mul4n <| .seq (.block (HComb.sum3 8 SLOTS)) <| .seq mul4n <| .seq (.block (HComb.sum4 8 SLOTS)) mul4n

/-- One word of each of the copies of `shifts`, below `rbx`. -/
def shBody : List Instr :=
  [.mov .rax (.mem (tbl (TB + 1 - 8))), .store (tbl (TB + 384 - 8)) .rax, .mov .rax (.mem (tbl (TB + 2 - 8))), .store (tbl (TB + 768 - 8)) .rax,
    .mov .rax (.mem (tbl (TB + 3 - 8))), .store (tbl (TB + 1152 - 8)) .rax, .alu .sub .rbx (.imm 8)]

/-- The table of bits from bit `r` on, at `TB + 384 r`, for `r = 1, 2, 3`: copies of its bytes from `TB + r`, a word of each a round,
from the top down, so that each reads the bytes from `TB + 384` before the first copy writes them. -/
def shifts : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm 384)]) (.loop (.block shBody) .ne)

/-- `B`, the table of its bits and its bits from the second, third and fourth on, and the constants. -/
def init : Prog isa :=
  .seq (.block (WinCfg.addConst 6 KS KD c0)) <| .seq (bits KD TB 56) <| .seq shifts <|
  .block (one ++ setConst 44 KC Avx2.knumN ++ setConst 24 MK mkNum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC))] : List Instr))

/-- `R` from the sum: its coordinates carried and packed, and `Z` reduced. -/
def toR (M : Mod) : Prog isa :=
  .seq (.block (carE .avx2 ++ save Fe48.X86_64.ST .avx2 ++ ([.vop .vzeroupper] : List Instr) ++ pack M 0 RX ++ pack M 1 RY ++ pack M 2 RZ ++
    setConst 6 DX (2 ^ 384 % Spec.P384.p)))
    (fprogB M [.mul RZ RZ DX])

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero, but `k₁` and `n - k₁`. -/
def comb (M : Mod) : Prog isa :=
  .seq init <| .seq start <| .seq (.loop (.seq step (.block [.alu .cmp .rbx (.imm 15)])) .ne) <| .seq dbl2 <| .seq dbl2 <|
  .seq (.block ([.mov32 .rbx (.imm 63)] : List Instr)) <| .seq (.loop (.seq step (.block [.alu .cmp .rbx (.imm 47)])) .ne) <|
  .seq dbl3 <| .seq sum (toR M)

end VG.Impl.Fe48.X86_64.P384.Avx2.HComb4
