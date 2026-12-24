module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Keccak-f[1600]: x86-64 with AVX-512

`vg_keccak_f1600_avx512(state = rdi, scratch = rsi)`, with the interface of
`vg_keccak_f1600` (`Impl/Sha3/X86_64.lean`): it applies Keccak-f[1600] to
the state at `rdi`, and leaves `scratch` alone.

The state is in five of the sixteen registers `zmm0`–`zmm15`, five lanes
in each, in the eight quadwords of a register; the other three quadwords
hold values nothing reads. Its rows are loaded with masked loads of five
quadwords (`kLoad`, the mask 0x1F in `eax`), row `y` to `zmm (pin y)`, and
stored back so after the rounds.

The rounds run as a loop of four blocks of six rounds (`round0`–`round5`),
each block leaving the lanes where it found them. Within a block the lanes
move between registers and quadwords: where a round leaves a lane is
where the next one reads it. A round computes `θ` as five column parities,
rotated to each lane with `vpermq` with the indices in a register; `ρ`
with `vprolvq`, each lane of a register by its own count; `π` by where the
lanes go; and `χ` with `vpternlogd`, after `vpermq` brings each lane's
neighbours `(x + 1, y)` and `(x + 2, y)` to its quadword. `ι` is a `vpxord`
with the round constant in quadword 0 of a register and zeros in the
others.

The order of a block's instructions, and the registers they use, were found
by timing many on Intel's and AMD's cores.

`vpermq`'s indices and `vprolvq`'s counts are constant vectors, of which
four are kept in `zmm12`–`zmm15` for the whole permutation and the others
loaded when used, from the table `tbl`: first, for each round, its round
constant and three zeros (loaded with a 256-bit load, `vmovdqu`, which
zeroes the upper half of the register); then the constant vectors, five
words apart (`cAt`), each with the first three words of the next as its
last three quadwords, which nothing reads either. `rcx = 192 b - 768` in
block `b` counts up to 0, which ends the loop, and indexes the round
constants.

It ends with `vzeroupper`: code that zeroes a vector register with a VEX
instruction (as the cleanup of its callers does) leaves the upper bits of
the vector registers marked as in use, and SSE code run after it, such as
its callers' callers, is then several times slower.

It writes only `rax`, `rcx`, `r8`, the flags and the vector registers.
Every address is a pointer plus a constant, or the table plus `rcx`, and
the only branch is the loop's, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Zmm

open VG.X86_64

/-- `zmm i`, for `i < 16`. -/
def zr (i : Nat) : XReg :=
  match i with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6
  | 7 => .xmm7 | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12
  | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- The name of the table. -/
def tblName : String := "VG_KECCAK_ZMM_TBL"

/-- The word of the table where constant vector `k` starts. -/
def cAt (k : Nat) : Nat := 96 + 5 * k

/-- The instructions of the rounds, on `zmm i` for `i < 16`. -/
inductive Op
  /-- `vpermq zmm d, zmm i, zmm s`: quadword `j` of `d` is quadword `i[j] mod 8` of `s`. -/
  | perm (d i s : Nat)
  /-- `vprolvq zmm d, zmm s, zmm c`: quadword `j` of `s` rotated left by `c[j] mod 64`. -/
  | rolv (d s c : Nat)
  /-- `vprolq zmm d, zmm s, 1`, as `vprorq` by 63. -/
  | rol1 (d s : Nat)
  /-- `vpxorq zmm d, zmm a, zmm b`. -/
  | xor (d a b : Nat)
  /-- `vpternlogq zmm d, zmm a, zmm b, imm`. -/
  | tern (d a b : Nat) (imm : BitVec 8)
  /-- `vmovdqa64 zmm d, zmm s`. -/
  | mov (d s : Nat)
  /-- `vmovdqu32 zmm d, [r8 + 8 cAt k]`: constant vector `k` of the table. -/
  | ldc (d k : Nat)
  /-- `vmovdqu ymm d, [r8 + rcx + 768 + 32 j]`: the round constant of round
  `j` of the block, and zeros. -/
  | ldrc (d j : Nat)

/-- The table: the round constants, then the constants. -/
def tbl : List (BitVec 64) :=
  [0x0000000000000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000008082, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x800000000000808a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000000000808b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000080000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008081, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008009, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000000000008a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000088, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000080008009, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000008000000a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000008000808b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x800000000000008b, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008089, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008003, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008002, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000000080, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x000000000000800a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x800000008000000a, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008081, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000000008080, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000080000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x8000000080008008, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000001, 0x0000000000000002, 0x0000000000000003, 0x0000000000000004,
    0x0000000000000000, 0x0000000000000004, 0x0000000000000000, 0x0000000000000001,
    0x0000000000000002, 0x0000000000000003, 0x0000000000000024, 0x000000000000002c,
    0x0000000000000006, 0x0000000000000037, 0x0000000000000014, 0x0000000000000003,
    0x000000000000000a, 0x000000000000002b, 0x0000000000000019, 0x0000000000000027,
    0x0000000000000029, 0x000000000000002d, 0x000000000000000f, 0x0000000000000015,
    0x0000000000000008, 0x0000000000000012, 0x0000000000000002, 0x000000000000003d,
    0x0000000000000038, 0x000000000000000e, 0x0000000000000000, 0x0000000000000001,
    0x000000000000003e, 0x000000000000001c, 0x000000000000001b, 0x0000000000000002,
    0x0000000000000003, 0x0000000000000004, 0x0000000000000000, 0x0000000000000001,
    0x0000000000000003, 0x0000000000000004, 0x0000000000000000, 0x0000000000000001,
    0x0000000000000002, 0x000000000000001b, 0x0000000000000027, 0x000000000000000e,
    0x0000000000000014, 0x0000000000000008, 0x000000000000003e, 0x000000000000002b,
    0x000000000000003d, 0x0000000000000006, 0x000000000000000f, 0x0000000000000000,
    0x0000000000000003, 0x0000000000000012, 0x0000000000000024, 0x0000000000000029,
    0x0000000000000001, 0x000000000000000a, 0x0000000000000002, 0x000000000000002c,
    0x000000000000002d, 0x000000000000001c, 0x0000000000000019, 0x0000000000000038,
    0x0000000000000037, 0x0000000000000015, 0x0000000000000003, 0x000000000000000f,
    0x000000000000000e, 0x0000000000000001, 0x0000000000000037, 0x0000000000000012,
    0x000000000000003e, 0x0000000000000014, 0x000000000000000a, 0x0000000000000015,
    0x0000000000000029, 0x000000000000003d, 0x000000000000001b, 0x000000000000002c,
    0x0000000000000019, 0x0000000000000024, 0x000000000000002b, 0x0000000000000008,
    0x0000000000000002, 0x000000000000001c, 0x0000000000000000, 0x0000000000000006,
    0x0000000000000027, 0x000000000000002d, 0x0000000000000038, 0x0000000000000003,
    0x0000000000000002, 0x0000000000000006, 0x0000000000000015, 0x000000000000001b,
    0x0000000000000012, 0x000000000000002c, 0x000000000000000f, 0x000000000000001c,
    0x0000000000000027, 0x0000000000000024, 0x000000000000002d, 0x000000000000003e,
    0x0000000000000019, 0x000000000000000e, 0x0000000000000029, 0x0000000000000001,
    0x000000000000002b, 0x0000000000000038, 0x0000000000000014, 0x0000000000000000,
    0x000000000000000a, 0x000000000000003d, 0x0000000000000037, 0x0000000000000008,
    0x0000000000000029, 0x0000000000000006, 0x000000000000000e, 0x000000000000000a,
    0x000000000000001c, 0x0000000000000024, 0x000000000000003d, 0x0000000000000027,
    0x0000000000000001, 0x0000000000000015, 0x0000000000000003, 0x000000000000003e,
    0x0000000000000008, 0x000000000000002c, 0x0000000000000038, 0x0000000000000012,
    0x000000000000002b, 0x000000000000001b, 0x000000000000002d, 0x0000000000000037,
    0x0000000000000000, 0x000000000000000f, 0x0000000000000014, 0x0000000000000002,
    0x0000000000000019, 0x0000000000000000, 0x0000000000000015, 0x000000000000002c,
    0x000000000000000e, 0x000000000000002b, 0x0000000000000024, 0x0000000000000038,
    0x000000000000000a, 0x000000000000001b, 0x000000000000000f, 0x0000000000000003,
    0x000000000000001c, 0x000000000000002d, 0x0000000000000014, 0x000000000000003d,
    0x0000000000000029, 0x0000000000000037, 0x0000000000000002, 0x0000000000000027,
    0x000000000000003e, 0x0000000000000012, 0x0000000000000019, 0x0000000000000001,
    0x0000000000000008, 0x0000000000000006, 0x0000000000000000, 0x0000000000000002,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000003, 0x0000000000000002,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000003, 0x0000000000000000,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000003, 0x0000000000000000,
    0x0000000000000002, 0x0000000000000003, 0x0000000000000000, 0x0000000000000002,
    0x0000000000000004, 0x0000000000000001, 0x0000000000000001, 0x0000000000000003,
    0x0000000000000000, 0x0000000000000002, 0x0000000000000004, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000]

/-- Round 0 of a block. -/
def round0 : List Op :=
  [.mov 7 0, .tern 7 1 3 0x96, .tern 7 8 4 0x96, .perm 2 15 7, .perm 6 12 7, .rol1 5 2, .tern 8 6 5 0x96,
    .ldc 7 2, .tern 1 6 5 0x96, .rolv 7 1 7, .perm 1 15 7, .ldc 7 3, .tern 3 6 5 0x96, .rolv 7 3 7, .ldc 3 4,
    .rolv 2 8 3, .ldc 9 5, .tern 4 6 5 0x96, .rolv 3 4 9, .ldc 4 6, .perm 3 12 3, .tern 0 6 5 0x96,
    .perm 5 14 7, .perm 2 13 2, .rolv 6 0 4, .mov 0 6, .tern 0 1 5 0xd2, .ldrc 4 0, .xor 4 0 4, .mov 0 1,
    .tern 0 5 2 0xd2, .tern 5 2 3 0xd2, .tern 2 3 6 0xd2, .tern 3 6 1 0xd2]

/-- Round 1 of a block. -/
def round1 : List Op :=
  [.perm 10 15 4, .perm 9 15 0, .perm 11 15 2, .perm 7 12 4, .perm 1 12 0, .perm 8 15 5, .xor 6 4 10,
    .perm 10 14 6, .xor 9 0 9, .tern 6 10 7 0x96, .perm 10 14 9, .tern 9 10 1 0x96, .xor 1 5 8, .perm 8 14 1,
    .perm 10 12 5, .tern 1 8 10 0x96, .perm 8 15 3, .xor 11 2 11, .perm 7 12 2, .perm 10 14 11,
    .tern 11 10 7 0x96, .xor 10 3 8, .perm 7 12 3, .perm 8 14 10, .tern 10 8 7 0x96, .ldc 8 9, .rol1 7 6,
    .tern 3 11 7 0x96, .rol1 7 9, .rol1 11 11, .tern 5 9 11 0x96, .rol1 11 1, .tern 0 6 11 0x96, .rol1 11 10,
    .ldc 9 10, .rolv 6 5 9, .rolv 8 3 8, .perm 6 15 6, .tern 4 10 7 0x96, .ldc 7 12, .rolv 3 0 7, .perm 7 14 8,
    .ldc 8 11, .rolv 5 4 8, .tern 2 1 11 0x96, .ldc 1 13, .mov 4 7, .rolv 0 2 1, .perm 2 12 0, .perm 0 13 3,
    .mov 1 5, .tern 4 5 0 0xd2, .tern 1 0 6 0xd2, .tern 0 6 2 0xd2, .tern 6 2 7 0xd2, .tern 2 7 5 0xd2,
    .ldrc 3 1, .perm 0 14 0, .perm 5 13 4, .xor 4 1 3]

/-- Round 2 of a block. -/
def round2 : List Op :=
  [.perm 3 12 6, .perm 7 15 2, .mov 6 4, .tern 6 0 3 0x96, .tern 6 7 5 0x96, .ldc 9 14, .perm 1 13 6,
    .rol1 2 1, .perm 6 14 6, .tern 0 6 2 0x96, .tern 5 6 2 0x96, .rolv 1 0 9, .tern 4 6 2 0x96, .ldc 8 15,
    .tern 3 6 2 0x96, .tern 7 6 2 0x96, .rolv 2 3 8, .ldc 8 17, .ldc 6 18, .ldc 0 16, .rolv 5 5 0, .rolv 0 7 8,
    .rolv 6 4 6, .perm 3 14 1, .mov 4 3, .perm 7 15 0, .perm 2 12 2, .mov 0 2, .tern 0 3 6 0xd2, .perm 8 13 5,
    .tern 4 6 8 0xd2, .perm 1 14 0, .perm 0 15 4, .tern 3 2 7 0x9a, .tern 6 8 7 0xd2, .tern 2 7 8 0x9a,
    .perm 5 12 2, .ldrc 2 2, .xor 2 6 2]

/-- Round 3 of a block. -/
def round3 : List Op :=
  [.perm 4 13 3, .mov 9 2, .tern 9 0 1 0x96, .tern 9 4 5 0x96, .perm 8 15 9, .ldc 6 21, .rol1 3 8,
    .perm 7 12 9, .tern 2 7 3 0x96, .tern 4 7 3 0x96, .tern 1 7 3 0x96, .tern 5 7 3 0x96, .ldc 9 19,
    .tern 0 7 3 0x96, .rolv 3 0 9, .ldc 0 20, .rolv 4 4 6, .rolv 1 1 0, .ldc 6 22, .rolv 7 5 6, .perm 0 15 1,
    .mov 9 0, .perm 1 13 3, .perm 8 12 4, .ldc 5 23, .rolv 6 2 5, .mov 3 1, .tern 3 8 6 0xd2, .perm 5 15 3,
    .mov 4 8, .tern 4 6 0 0xd2, .perm 10 14 7, .tern 9 10 1 0xd2, .perm 2 14 9, .tern 1 10 8 0xc6,
    .perm 7 12 1, .tern 6 0 10 0xd2, .perm 1 13 4, .ldrc 3 3, .xor 0 6 3]

/-- Round 4 of a block. -/
def round4 : List Op :=
  [.mov 8 0, .tern 8 5 2 0x96, .tern 8 1 7 0x96, .perm 4 13 8, .perm 6 14 8, .rol1 3 4, .tern 2 6 3 0x96,
    .tern 5 6 3 0x96, .tern 1 6 3 0x96, .ldc 9 24, .rolv 8 5 9, .perm 4 14 8, .ldc 9 26, .tern 7 6 3 0x96,
    .rolv 5 7 9, .tern 0 6 3 0x96, .ldc 3 25, .rolv 3 2 3, .ldc 2 27, .rolv 2 1 2, .perm 1 13 5, .perm 6 15 2,
    .ldc 5 28, .rolv 2 0 5, .mov 0 4, .perm 5 12 3, .mov 3 5, .tern 3 4 2 0xd2, .perm 3 12 3, .tern 0 2 1 0xd2,
    .perm 8 14 0, .tern 4 5 6 0x9a, .tern 5 6 1 0x9a, .ldrc 7 4, .tern 2 1 6 0xd2, .xor 0 2 7]

/-- Round 5 of a block. -/
def round5 : List Op :=
  [.mov 1 0, .tern 1 8 3 0x96, .perm 5 13 5, .perm 6 15 4, .tern 1 6 5 0x96, .perm 2 14 1, .rol1 4 2,
    .ldc 2 29, .perm 10 13 1, .tern 0 10 4 0x96, .rolv 0 0 2, .tern 8 10 4 0x96, .ldc 2 31, .ldc 1 30,
    .rolv 9 8 1, .ldc 7 36, .ldc 1 35, .tern 3 10 4 0x96, .rolv 11 3 2, .tern 6 10 4 0x96, .ldc 2 32,
    .rolv 3 6 2, .ldc 2 34, .tern 5 10 4 0x96, .ldc 6 33, .rolv 5 5 6, .ldc 6 35, .perm 8 6 9, .perm 7 7 0,
    .perm 10 1 0, .ldc 1 37, .perm 6 1 9, .ldc 4 34, .perm 9 2 9, .ldc 2 38, .ldc 1 37, .perm 0 4 0,
    .tern 7 10 0 0x9a, .perm 0 1 11, .ldc 4 34, .perm 1 4 11, .ldc 10 36, .perm 11 2 11, .ldc 4 37,
    .perm 4 4 3, .ldc 2 38, .perm 10 10 3, .perm 3 2 3, .ldc 2 36, .tern 4 3 10 0x9a, .tern 1 0 11 0x9a,
    .ldrc 0 5, .ldc 10 35, .tern 8 9 6 0x9a, .perm 6 10 5, .ldc 3 38, .perm 3 3 5, .xor 0 7 0, .perm 7 2 5,
    .tern 3 7 6 0x9a]

/-- The instruction. -/
def Op.instr : Op → Instr
  | .perm d i s => .zop (.vpermqv (zr d) (zr i) (zr s))
  | .rolv d s c => .zop (.vprolvq (zr d) (zr s) (zr c))
  | .rol1 d s => .zop (.vprorq (zr d) (zr s) 63)
  | .xor d a b => .zop (.zbin .vpxord (zr d) (zr a) (zr b))
  | .tern d a b imm => .zop (.vpternlogd (zr d) (zr a) (zr b) imm)
  | .mov d s => .zop (.vmovdqa64 (zr d) (zr s))
  | .ldc d k => .vmovdqu32Tbl (zr d) { base := .r8, disp := ((8 * cAt k : Nat) : Int) } tblName tbl
  | .ldrc d j => .vmovdquTbl (zr d) { base := .r8, index := some .rcx, disp := ((768 + 32 * j : Nat) : Int) }
      tblName tbl

/-- The register of row `y` between blocks. -/
def pin (y : Nat) : Nat := [0, 1, 3, 8, 4].getD y 0

/-- The constant vectors kept in registers, and their registers. -/
def pinned : List (Nat × Nat) := [(15, 0), (14, 7), (13, 8), (12, 1)]

/-- `rcx`, the constants kept in registers, and the rows from the state at `rdi`. -/
def prologue : List Instr :=
  [.mov .rax (.imm 0x1F), .leaSym .r8 tblName, .mov .rcx (.imm (-768))] ++
  (pinned.map fun p => Op.ldc p.1 p.2).map Op.instr ++
  (List.range 5).flatMap fun y => [.kLoad .rax (zr (pin y)) { base := .rdi, disp := ((40 * y : Nat) : Int) }]

/-- Six rounds, and the next block's round constants (setting ZF after the last). -/
def body : List Instr :=
  (round0 ++ round1 ++ round2 ++ round3 ++ round4 ++ round5).map Op.instr ++
  ([.alu .add .rcx (.imm 192)] : List Instr)

/-- The rows back to the state at `rdi`. -/
def epilogue : List Instr :=
  (List.range 5).flatMap fun y => [.kStore { base := .rdi, disp := ((40 * y : Nat) : Int) } .rax (zr (pin y))]

def permute : Prog isa :=
  .seq (.block prologue) (.seq (.loop (.block body) .ne) (.seq (.block epilogue) (.block [.vop .vzeroupper])))

/-! ## Whole blocks of data -/

/-- `r11`: a mask of the lanes of a block, `2 ^ (r15 / 8) - 1`. -/
def laneMask : List Instr :=
  [.mov .r11 (.imm 1), .mov .rcx (.reg .r15), .shift .shr .rcx 3, .shiftCl .shl .r11, .alu .sub .r11 (.imm 1)]

/-- The block of data at `r13` into the rows of the state: into row `y`, the lanes that `r11` says. The bits of a
row's mask above the fifth only load more of the block, to quadwords nothing reads. -/
def xorRows : List Instr :=
  (List.range 5).flatMap fun y =>
    [.mov .r10 (.reg .r11)] ++ (if y = 0 then [] else [.shift .shr .r10 (5 * y)]) ++
      [.kLoad .r10 (zr 5) { base := .r13, disp := ((40 * y : Nat) : Int) }, Op.instr (.xor (pin y) (pin y) 5)]

/-- A block of data into the state, and `rcx` for the next rounds. -/
def absorbBlock : List Instr :=
  xorRows ++ ([.alu .add .r13 (.reg .r15), .alu .sub .r14 (.reg .r15), .mov .rcx (.imm (-768))] : List Instr)

/-- The rounds, then a block of data if there is a whole one: `rcx` is 0 (and ZF set) if there is not. -/
def blocksBody : Prog isa :=
  .seq (.loop (.block body) .ne) (.seq (.block [.alu .cmp .r14 (.reg .r15)])
    (.seq (.ite .b (.block []) (.block absorbBlock)) (.block [.alu .test .rcx (.reg .rcx)])))

/-- `vg_keccak_absorb_blocks_avx512`: what `absorb` (`Impl/Sha3/X86_64/Stream.lean`) calls when a block is complete.
It permutes the state at `rdi`, then absorbs the whole blocks of `r15` bytes of the `r14` bytes of data at `r13`, with
the state in registers from one block to the next, and leaves the data after them in `r13` and `r14`. It writes
`r10`, `r11` too, and otherwise keeps to `permute`'s interface. -/
def absorbBlocks : Prog isa :=
  .seq (.block laneMask) (.seq (.block prologue) (.seq (.loop blocksBody .ne)
    (.seq (.block epilogue) (.block [.vop .vzeroupper]))))

end VG.Impl.Sha3.X86_64.Zmm
