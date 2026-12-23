module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Keccak-f[1600]: x86-64 with AVX-512

`vg_keccak_f1600_avx512(state = rdi, scratch = rsi)`, with the interface of
`vg_keccak_f1600` (`Impl/Sha3/X86_64.lean`): it applies Keccak-f[1600] to
the state at `rdi`, and leaves `scratch` alone.

The state is in five of the sixteen registers `zmm0`–`zmm15`, five lanes
in each, in the low quadwords of a register; the other three hold values
nothing reads. Between iterations a register holds a line of lanes, not a
row: quadword `x` of `zmm r` is lane `(x, y)` with
`y = x - r - (0, 1, 1, 0, 0)[x] mod 5` (`lineOf`), so that every quadword of
a register is in another column. The rows are loaded with masked loads of
five quadwords (`kLoad`, the mask 0x1F in `eax`) to `zmm5`–`zmm9`, from
which the lines are picked quadword by quadword (`gather`), and the reverse
at the end (`scatter`).

The rounds run as a loop of eight blocks of three rounds (`round0`–`round2`),
each block leaving the lanes where it found them. Within a block the lanes
move between registers and quadwords: where a round leaves a lane is
where the next one reads it. A round computes `θ` as five column parities,
rotated to each lane with `vpermq` with the indices in a register; `ρ`
with `vprolvq`, each lane of a register by its own count; `π` and the
neighbours `(x + 1, y)` and `(x + 2, y)` of `χ` with `vpermq`, `vpermt2d`
(quadwords of two registers) and `vpternlogd` with a mask vector; and `χ`
with `vpternlogd`. `ι` is a `vpxord` with the round constant in quadword 0
of a register and zeros in the others.

The indices, counts and masks are constant vectors, of which four are kept
in `zmm12`–`zmm15` for the whole permutation and the others loaded when
used, from the table `tbl`: first, for each round, its round
constant and three zeros (loaded with a 256-bit load, `vmovdqu`, which
zeroes the upper half of the register); then the constant vectors, five
words apart (`cAt`), each with the first three words of the next as its
last three quadwords, which nothing reads either. `rcx = 96 b - 768` in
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
  /-- `vpermt2d zmm d, zmm i, zmm s`, with each quadword of `i` the numbers `2 q` and `2 q + 1` of the halves of
  quadword `q`: quadword `j` of `d` is quadword `q` of `d` for `q < 8`, or quadword `q - 8` of `s`. -/
  | perm2 (d i s : Nat)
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
    0x0000000000000004, 0x0000000000000000, 0x0000000000000001, 0x0000000000000002,
    0x0000000000000003, 0x0000000000000003, 0x0000000000000004, 0x0000000000000000,
    0x0000000000000001, 0x0000000000000002, 0x0000000000000002, 0x0000000000000003,
    0x0000000000000004, 0x0000000000000000, 0x0000000000000001, 0x0000000000000001,
    0x0000000000000002, 0x0000000000000003, 0x0000000000000004, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0xffffffffffffffff, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0xffffffffffffffff, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
    0x0000000000000000, 0x0000000000000000, 0xffffffffffffffff, 0x0000000000000000,
    0xffffffffffffffff, 0x0000000000000000, 0x0000000000000000, 0xffffffffffffffff,
    0x0000000000000012, 0x000000000000000a, 0x000000000000003e, 0x0000000000000019,
    0x0000000000000014, 0x0000000000000029, 0x000000000000002c, 0x000000000000003d,
    0x0000000000000037, 0x000000000000001b, 0x0000000000000000, 0x000000000000002d,
    0x0000000000000006, 0x0000000000000015, 0x0000000000000027, 0x0000001300000012,
    0x0000001500000014, 0x0000000700000006, 0x0000001900000018, 0x0000001100000010,
    0x0000000000000003, 0x0000000000000001, 0x000000000000000f, 0x000000000000001c,
    0x000000000000000e, 0x0000001900000018, 0x0000001100000010, 0x0000001300000012,
    0x0000001500000014, 0x0000000700000006, 0x0000000000000024, 0x0000000000000002,
    0x000000000000002b, 0x0000000000000038, 0x0000000000000008, 0x0000001500000014,
    0x0000000700000006, 0x0000001900000018, 0x0000001100000010, 0x0000001300000012,
    0x0000001700000016, 0x0000000900000008, 0x0000000100000000, 0x0000000300000002,
    0x0000000500000004, 0x0000000000000029, 0x0000000000000038, 0x0000000000000001,
    0x0000000000000014, 0x000000000000002b, 0x0000000000000003, 0x0000000000000015,
    0x0000000000000002, 0x000000000000001b, 0x0000000000000006, 0x0000000000000012,
    0x000000000000001c, 0x000000000000002c, 0x0000000000000027, 0x000000000000000f,
    0x0000000000000024, 0x0000000000000019, 0x000000000000002d, 0x000000000000000e,
    0x000000000000003e, 0x0000000000000000, 0x0000000000000037, 0x000000000000000a,
    0x0000000000000008, 0x000000000000003d, 0x0000000000000012, 0x000000000000002d,
    0x000000000000002b, 0x0000000000000037, 0x000000000000001b, 0x0000000000000003,
    0x000000000000002c, 0x000000000000003e, 0x0000000000000038, 0x0000000000000008,
    0x0000000000000024, 0x0000000000000001, 0x000000000000003d, 0x0000000000000015,
    0x0000000000000027, 0x0000000000000029, 0x000000000000000a, 0x0000000000000006,
    0x000000000000001c, 0x000000000000000e, 0x0000000000000000, 0x0000000000000002,
    0x000000000000000f, 0x0000000000000019, 0x0000000000000014, 0x0000000100000000,
    0x0000001100000010, 0x0000001900000018, 0x0000000500000004, 0x0000000300000002,
    0x0000000700000006, 0x0000001700000016, 0x0000001500000014, 0x0000000100000000,
    0x0000000900000008, 0x0000001500000014, 0x0000000500000004, 0x0000000300000002,
    0x0000001900000018, 0x0000001700000016, 0x0000001300000012, 0x0000000300000002,
    0x0000000100000000, 0x0000001700000016, 0x0000001500000014, 0x0000000900000008,
    0x0000001900000018, 0x0000001700000016, 0x0000000300000002, 0x0000000100000000,
    0x0000000000000000, 0x0000000000000000, 0x0000000000000000]

/-- Round 0 of a block. -/
def round0 : List Op :=
  [.mov 6 1, .tern 6 2 3 0x96, .ldc 5 7, .tern 5 2 0 0xca, .tern 6 4 0 0x96, .perm 7 15 6,
    .rol1 10 7, .ldc 11 7, .tern 11 4 2 0xca, .ldc 9 7, .tern 9 3 1 0xca, .perm 7 12 6,
    .tern 9 7 10 0x96, .tern 11 7 10 0x96, .ldc 6 8, .rolv 2 9 6, .ldc 6 7, .tern 6 0 3 0xca,
    .tern 5 7 10 0x96, .ldc 8 9, .rolv 9 11 8, .ldc 8 10, .rolv 11 5 8, .ldc 8 11, .mov 3 2,
    .perm2 3 8 9, .tern 6 7 10 0x96, .ldc 8 7, .tern 8 1 4 0xca, .ldc 5 12, .rolv 1 6 5, .ldc 6 13,
    .perm2 9 6 1, .tern 8 7 10 0x96, .ldc 7 14, .rolv 10 8 7, .ldc 6 15, .perm2 1 6 10, .ldc 6 16,
    .perm2 2 6 11, .ldc 6 5, .tern 6 10 11 0xca, .mov 10 3, .tern 10 1 2 0xd2, .mov 11 6,
    .tern 11 3 1 0xd2, .tern 1 2 9 0xd2, .tern 2 9 6 0xd2, .perm 2 12 2, .perm 7 13 10,
    .tern 9 6 3 0xd2, .perm 1 15 1, .ldrc 0 0, .xor 10 11 0]

/-- Round 1 of a block. -/
def round1 : List Op :=
  [.mov 6 7, .tern 6 1 2 0x96, .perm 5 14 9, .tern 6 5 10 0x96, .perm 4 14 6, .rol1 9 4,
    .perm 8 13 6, .tern 7 8 9 0x96, .ldc 11 17, .rolv 7 7 11, .tern 5 8 9 0x96, .ldc 11 18,
    .rolv 5 5 11, .tern 2 8 9 0x96, .ldc 3 19, .rolv 2 2 3, .tern 1 8 9 0x96, .perm 6 15 5,
    .ldc 11 20, .rolv 1 1 11, .perm 2 14 2, .tern 10 8 9 0x96, .perm 1 13 1, .perm 11 12 7,
    .ldc 9 21, .rolv 4 10 9, .mov 5 6, .tern 5 1 4 0xd2, .mov 9 4, .tern 9 2 11 0xd2, .ldrc 8 1,
    .xor 8 9 8, .mov 10 2, .tern 10 11 6 0xd2, .tern 11 6 1 0xd2, .perm 9 14 5, .perm 5 12 10,
    .perm 10 13 11, .tern 1 4 2 0xd2, .perm 1 15 1]

/-- Round 2 of a block. -/
def round2 : List Op :=
  [.mov 7 5, .tern 7 10 9 0x96, .tern 7 1 8 0x96, .perm 3 15 7, .perm 11 12 7, .rol1 2 3,
    .tern 5 11 2 0x96, .tern 1 11 2 0x96, .ldc 7 22, .rolv 1 1 7, .perm 1 14 1, .tern 10 11 2 0x96,
    .ldc 7 23, .rolv 7 10 7, .ldc 6 24, .rolv 6 5 6, .tern 9 11 2 0x96, .ldc 5 25, .rolv 10 9 5,
    .perm 4 12 10, .tern 8 11 2 0x96, .perm 9 15 7, .ldc 11 26, .rolv 8 8 11, .mov 11 8,
    .tern 11 9 1 0xd2, .perm 2 13 6, .mov 6 9, .tern 6 1 2 0xd2, .tern 1 2 4 0xd2, .tern 2 4 8 0xd2,
    .tern 4 8 9 0xd2, .ldc 5 27, .mov 0 11, .perm2 0 5 6, .ldc 9 28, .mov 3 2, .perm2 3 9 4,
    .ldc 5 29, .perm2 2 5 1, .ldc 8 30, .perm2 1 8 6, .ldc 8 31, .perm2 4 8 11, .ldrc 11 2,
    .xor 0 0 11]

/-- The instruction. -/
def Op.instr : Op → Instr
  | .perm d i s => .zop (.vpermqv (zr d) (zr i) (zr s))
  | .perm2 d i s => .zop (.vpermt2d (zr d) (zr i) (zr s))
  | .rolv d s c => .zop (.vprolvq (zr d) (zr s) (zr c))
  | .rol1 d s => .zop (.vprorq (zr d) (zr s) 63)
  | .xor d a b => .zop (.zbin .vpxord (zr d) (zr a) (zr b))
  | .tern d a b imm => .zop (.vpternlogd (zr d) (zr a) (zr b) imm)
  | .mov d s => .zop (.vmovdqa64 (zr d) (zr s))
  | .ldc d k => .vmovdqu32Tbl (zr d) { base := .r8, disp := ((8 * cAt k : Nat) : Int) } tblName tbl
  | .ldrc d j => .vmovdquTbl (zr d) { base := .r8, index := some .rcx, disp := ((768 + 32 * j : Nat) : Int) }
      tblName tbl

/-- The register of `zmm0`–`zmm4` that holds lane `(x, y)` between iterations, at quadword `x`. -/
def lineOf (x y : Nat) : Nat := (x + 10 - y - [0, 1, 1, 0, 0].getD x 0) % 5

/-- The constant vectors kept in registers, and their registers: the rotations of five quadwords. -/
def pinned : List (Nat × Nat) := [(12, 0), (13, 1), (14, 2), (15, 3)]

/-- `zmm d` from the quadwords `x` of `zmm (f x)`, with `zmm11` as a temporary, where `f 0 = f 1`: constant vector
`2 + x` is ones in quadword `x` and zeros in the others. -/
def pick (d : Nat) (f : Nat → Nat) : List Op :=
  .mov d (f 0) :: [2, 3, 4].flatMap fun x => [.ldc 11 (2 + x), .tern d (f x) 11 0xd8]

/-- The lines of the state in `zmm0`–`zmm4` from its rows in `zmm5`–`zmm9`. -/
def gather : List Op := (List.range 5).flatMap fun r => pick r fun x => 5 + (x + 10 - r - [0, 1, 1, 0, 0].getD x 0) % 5

/-- The rows in `zmm5`–`zmm9` from the lines. -/
def scatter : List Op := (List.range 5).flatMap fun y => pick (5 + y) fun x => lineOf x y

/-- `rcx`, the rows from the state at `rdi`, their lines, and the constants kept in registers. -/
def prologue : List Instr :=
  [.mov .rax (.imm 0x1F), .leaSym .r8 tblName, .mov .rcx (.imm (-768))] ++
  ((List.range 5).flatMap fun y => [.kLoad .rax (zr (5 + y)) { base := .rdi, disp := ((40 * y : Nat) : Int) }]) ++
  (gather ++ pinned.map fun p => Op.ldc p.1 p.2).map Op.instr

/-- Three rounds, and the next ones' round constants (setting ZF after the last). -/
def body : List Instr :=
  (round0 ++ round1 ++ round2).map Op.instr ++ ([.alu .add .rcx (.imm 96)] : List Instr)

/-- The rows back to the state at `rdi`. -/
def epilogue : List Instr :=
  scatter.map Op.instr ++
  (List.range 5).flatMap fun y => [.kStore { base := .rdi, disp := ((40 * y : Nat) : Int) } .rax (zr (5 + y))]

def permute : Prog isa :=
  .seq (.block prologue) (.seq (.loop (.block body) .ne) (.seq (.block epilogue) (.block [.vop .vzeroupper])))

end VG.Impl.Sha3.X86_64.Zmm
