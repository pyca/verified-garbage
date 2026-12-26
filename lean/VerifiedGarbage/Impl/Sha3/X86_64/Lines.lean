module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Keccak-f[1600]: x86-64 with AVX-512, one state in five lines

`vg_keccak_f1600_avx512_lines(state = rdi, scratch = rsi)`, with the interface of
`vg_keccak_f1600` (`Impl/Sha3/X86_64.lean`): it applies Keccak-f[1600] to the
state at `rdi`, and leaves `scratch` alone. Its rounds are crypto-notes'
(`keccak_permute1_avx512`, note 000003), instruction for instruction, with the
registers it names, in the order it found by search.

The state is in `zmm0`–`zmm4`, a *line* in each: quadword `x` of line `r` is
the lane `(x, Y r x)` (`Y`), and quadwords 5–7 hold values nothing reads (every
index of a `vpermq` or `vpermi2q` in quadwords 0–4 picks a quadword 0–4 of a
source). In memory the state is in rows, lane `(x, y)` at word `x + 5 y`.
Line `r` takes quadwords 0 and 1 from row `Y r 0`, and quadwords 2, 3 and 4
each from another row, so a row is loaded to `zmm 9 + y` with a masked load
of five quadwords (`kLoad`, the mask 0x1F in `eax`), and a line built from
rows with three `vpblendmq`, under the masks 4, 8 and 16 (`k4`, `k2`, `k5`);
and since a row takes its quadwords from the lines in the same way (`rowOf`),
back so.

A loop of three rounds runs eight times. Four of its constant vectors stay
in `zmm5`–`zmm8`; the others are loaded from the table `tbl` where they are
used, into registers or as the counts of `vprolvq`: each is five words, of
the 28 one after another, so that a load of eight words has the first three
words of the next in quadwords 5–7. `ι` is a `vpxorq` with eight words of the
table from word 144: the round constant and seven zeros, at
`r8 + 8 rcx + 1536 + 1152 + 64 j` in round `j` of an iteration, where `rcx`
counts from -192 up to 0 by 24, which ends the loop. The masks of its blends
are `k3` (18) and `k2` (8).

It ends with `vzeroupper`.

It writes only `rax`, `rcx`, `r8`, the flags, the vector registers and `k1`–`k5`.
Every address is a pointer plus a constant, or the table plus `rcx`, and
the only branch is the loop's, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Lines

open VG.X86_64

/-- `zmm i`, for `i < 32`. -/
def vr (i : Nat) : VReg :=
  match i with
  | 0 => .lo .xmm0 | 1 => .lo .xmm1 | 2 => .lo .xmm2 | 3 => .lo .xmm3 | 4 => .lo .xmm4 | 5 => .lo .xmm5
  | 6 => .lo .xmm6 | 7 => .lo .xmm7 | 8 => .lo .xmm8 | 9 => .lo .xmm9 | 10 => .lo .xmm10 | 11 => .lo .xmm11
  | 12 => .lo .xmm12 | 13 => .lo .xmm13 | 14 => .lo .xmm14 | 15 => .lo .xmm15
  | 16 => .hi .xmm16 | 17 => .hi .xmm17 | 18 => .hi .xmm18 | 19 => .hi .xmm19 | 20 => .hi .xmm20
  | 21 => .hi .xmm21 | 22 => .hi .xmm22 | 23 => .hi .xmm23 | 24 => .hi .xmm24 | 25 => .hi .xmm25
  | 26 => .hi .xmm26 | 27 => .hi .xmm27 | 28 => .hi .xmm28 | 29 => .hi .xmm29 | 30 => .hi .xmm30
  | _ => .hi .xmm31

/-- `zmm i`, for `i < 16`. -/
def xr (i : Nat) : XReg :=
  match i with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6
  | 7 => .xmm7 | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12
  | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

/-- `k i`, for `0 < i < 8`. -/
def kr (i : Nat) : KReg :=
  match i with
  | 1 => .k1 | 2 => .k2 | 3 => .k3 | 4 => .k4 | 5 => .k5 | 6 => .k6 | _ => .k7

/-- The row of quadword `x` of line `r`. -/
def Y (r x : Nat) : Nat :=
  ([[0, 0, 1, 3, 4], [4, 4, 0, 2, 3], [3, 3, 4, 1, 2], [2, 2, 3, 0, 1], [1, 1, 2, 4, 0]].getD r []).getD x 0

/-- The line of quadword `x` of row `y`: the same table (`Y`). -/
def rowOf (y x : Nat) : Nat := Y y x

/-- The name of the table. -/
def tblName : String := "VG_KECCAK_LINES_TBL"

/-- The constant vectors, five words each. -/
def cvec : List (List Nat) := [[4, 0, 1, 2, 3], [2, 3, 4, 0, 1], [1, 2, 3, 4, 0], [3, 4, 0, 1, 2], [12, 8, 9, 10, 3], [9, 10, 3, 12, 8], [3, 12, 8, 9, 10], [18, 10, 62, 25, 20], [41, 44, 61, 55, 27], [0, 45, 6, 21, 39], [3, 1, 15, 28, 14], [10, 3, 12, 8, 9], [36, 2, 43, 56, 8], [41, 56, 1, 20, 43], [3, 21, 2, 27, 6], [18, 28, 44, 39, 15], [36, 25, 45, 14, 62], [0, 55, 10, 8, 61], [12, 4, 3, 9, 8], [0, 8, 12, 2, 1], [18, 45, 43, 55, 27], [36, 1, 61, 21, 39], [41, 10, 6, 28, 14], [3, 44, 62, 56, 8], [3, 11, 10, 0, 4], [0, 2, 15, 25, 20], [1, 9, 8, 3, 2], [2, 10, 9, 4, 3]]

/-- The round constants. -/
def rcs : List (BitVec 64) := [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The table: the constant vectors, four zeros, then each round constant
and seven zeros. -/
def tbl : List (BitVec 64) :=
  (cvec.flatMap fun v => v.map fun n => BitVec.ofNat 64 n) ++ [0, 0, 0, 0] ++
    rcs.flatMap fun r => [r, 0, 0, 0, 0, 0, 0, 0]

/-- The instructions of the rounds, on `zmm i` for `i < 32`. -/
inductive Op
  /-- `vpermq zmm d, zmm i, zmm s` -/
  | perm (d i s : Nat)
  /-- `vpermi2q zmm d, zmm a, zmm b`: the indices in `d`. -/
  | perm2 (d a b : Nat)
  /-- `vprolvq zmm d, zmm s, [r8 + 40 k]`: the counts constant vector `k`. -/
  | rolv (d s k : Nat)
  /-- `vprolq zmm d, zmm s, 1`, as `vprorq` by 63. -/
  | rol1 (d s : Nat)
  /-- `vpternlogq zmm d, zmm a, zmm b, imm` -/
  | tern (d a b : Nat) (imm : BitVec 8)
  /-- `vpxorq zmm d, zmm a, zmm b` -/
  | xor (d a b : Nat)
  /-- `vmovdqa64 zmm d, zmm s` -/
  | mov (d s : Nat)
  /-- `vpblendmq zmm d {k}, zmm a, zmm b`: `b`'s quadwords where `k` is set. -/
  | blend (d k a b : Nat)
  /-- `vmovdqu32 zmm d, [r8 + 40 k]`: constant vector `k`. -/
  | ldc (d k : Nat)
  /-- `vpxorq zmm d, zmm d, [r8 + 8 rcx + 2688 + 64 j]`: `ι` of round `j` of an iteration. -/
  | iota (d j : Nat)

/-- The instruction. -/
def Op.instr : Op → Instr
  | .perm d i s => .e5op (.vpermqv (vr d) (vr i) (vr s))
  | .perm2 d a b => .e5op (.vpermi2q (vr d) (vr a) (vr b))
  | .rolv d s k => .ememTbl (.vprolvq (vr s)) (vr d) { base := .r8, disp := ((40 * k : Nat) : Int) } tblName tbl
  | .rol1 d s => .e5op (.vprorq (vr d) (vr s) 63)
  | .tern d a b imm => .e5op (.vpternlogq (vr d) (vr a) (vr b) imm)
  | .xor d a b => .e5op (.bin .vpxorq (vr d) (vr a) (vr b))
  | .mov d s => .e5op (.vmovdqa64 (vr d) (vr s))
  | .blend d k a b => .ekop (.vpblendmq (vr a) (vr b)) (vr d) (kr k) false
  | .ldc d k => .ememTbl .vmovdqu32 (vr d) { base := .r8, disp := ((40 * k : Nat) : Int) } tblName tbl
  | .iota d j => .ememTbl (.bin .vpxorq (vr d)) (vr d)
      { base := .r8, index := some .rcx, scale := 8, disp := ((2688 + 64 * j : Nat) : Int) } tblName tbl

/-- Three rounds: crypto-notes' loop body. -/
def rounds : List Op :=
  [.ldc 31 4, .mov 29 1, .tern 29 2 3 0x96, .blend 22 3 0 2, .tern 29 4 0 0x96, .perm 16 5 29,
    .rol1 13 16, .ldc 27 5, .ldc 20 6, .blend 2 3 2 4, .blend 25 3 1 3, .perm 19 8 29,
    .tern 25 19 13 0x96, .rolv 28 25 7, .blend 21 3 3 0, .tern 2 19 13 0x96, .rolv 23 2 8, .tern 22 19 13 0x96,
    .rolv 14 22 9, .perm2 27 28 23, .mov 10 27, .tern 21 19 13 0x96, .rolv 15 21 10, .perm2 31 23 15,
    .blend 25 3 4 1, .ldc 1 11, .tern 25 19 13 0x96, .rolv 9 25 12, .perm2 20 14 28, .perm2 1 15 9,
    .blend 15 2 14 9, .mov 2 15, .tern 15 27 1 0xd2, .tern 27 1 20 0xd2, .tern 1 20 31 0xd2, .tern 20 31 2 0xd2,
    .perm 4 8 20, .perm 17 7 27, .tern 31 2 10 0xd2, .mov 23 17, .perm 24 5 1, .iota 15 0,
    .perm 29 6 31, .tern 23 24 4 0x96, .tern 23 29 15 0x96, .perm 26 6 23, .rol1 10 26, .perm 27 7 23,
    .tern 17 27 10 0x96, .rolv 11 17 13, .tern 29 27 10 0x96, .rolv 30 29 14, .tern 4 27 10 0x96, .rolv 4 4 15,
    .tern 24 27 10 0x96, .rolv 14 24 16, .perm 1 6 4, .mov 16 1, .tern 15 27 10 0x96, .rolv 9 15 17,
    .mov 29 9, .perm 28 8 11, .perm 20 7 14, .ldc 4 18, .tern 9 1 28 0xd2, .perm 27 5 30,
    .tern 1 28 27 0xd2, .tern 28 27 20 0xd2, .perm 24 8 1, .perm 10 7 28, .tern 27 20 29 0xd2, .perm 14 6 27,
    .mov 11 24, .tern 20 29 16 0xd2, .ldc 0 19, .iota 9 1, .perm 29 5 20, .tern 11 10 14 0x96,
    .tern 11 29 9 0x96, .perm 18 5 11, .perm 26 8 11, .rol1 22 18, .tern 29 26 22 0x96, .rolv 11 29 20,
    .tern 24 26 22 0x96, .rolv 16 24 21, .tern 14 26 22 0x96, .rolv 12 14 22, .tern 10 26 22 0x96, .rolv 24 10 23,
    .perm 13 5 24, .mov 17 13, .perm 24 6 11, .ldc 3 24, .perm 20 7 16, .perm 18 8 12,
    .tern 9 26 22 0x96, .rolv 9 9 25, .mov 27 9, .tern 9 13 24 0xd2, .tern 13 24 20 0xd2, .perm2 0 9 13,
    .tern 24 20 18 0xd2, .tern 20 18 27 0xd2, .tern 18 27 17 0xd2, .ldc 1 26, .perm2 3 20 18, .ldc 2 27,
    .perm2 2 24 20, .perm2 1 13 24, .perm2 4 9 18, .iota 0 2]

/-- `k r` := `m`, through `rax`. -/
def setK (r m : Nat) : List Instr := [.mov .rax (.imm m), .kop (.kmovq (kr r) .rax)]

/-- The masks of the blends. -/
def masks : List Instr := setK 2 8 ++ setK 3 18 ++ setK 4 4 ++ setK 5 16

/-- `zmm d` from `zmm (s 0)`–`zmm (s 4)` (`s x` for quadword `x`), through
three blends: quadwords 0 and 1 of `s 0`, then 2, 3 and 4 of the others. -/
def gather (d : Nat) (s : Nat → Nat) : List Op :=
  [.blend d 4 (s 0) (s 2), .blend d 2 d (s 3), .blend d 5 d (s 4)]

/-- Lines `zmm0`–`zmm4` from rows `zmm9`–`zmm13`. -/
def toLines : List Op := (List.range 5).flatMap fun r => gather r fun x => 9 + Y r x

/-- Rows `zmm9`–`zmm13` from lines `zmm0`–`zmm4`. -/
def toRows : List Op := (List.range 5).flatMap fun y => gather (9 + y) fun x => rowOf y x

/-- The rows of the state at `rdi` to `zmm9`–`zmm13`. -/
def loadRows : List Instr :=
  .mov .rax (.imm 0x1F) ::
    (List.range 5).map fun y => .kLoad .rax (xr (9 + y)) { base := .rdi, disp := ((40 * y : Nat) : Int) }

/-- Rows `zmm9`–`zmm13` back to the state at `rdi`. -/
def storeRows : List Instr :=
  .mov .rax (.imm 0x1F) ::
    (List.range 5).map fun y => .kStore { base := .rdi, disp := ((40 * y : Nat) : Int) } .rax (xr (9 + y))

/-- The table, the masks, the lines and the constant vectors kept in registers. -/
def prologue : List Instr :=
  [.leaSym .r8 tblName] ++ masks ++ loadRows ++ toLines.map Op.instr ++
    ([.ldc 8 0, .ldc 6 1, .ldc 5 2, .ldc 7 3] : List Op).map Op.instr

/-- Three rounds, and the next iteration's round constants (setting ZF after the last). -/
def body : List Instr := rounds.map Op.instr ++ ([.alu .add .rcx (.imm 24)] : List Instr)

/-- The lines back to the state at `rdi`. -/
def epilogue : List Instr := toRows.map Op.instr ++ storeRows

def permute : Prog isa :=
  .seq (.block (prologue ++ [.mov .rcx (.imm (-192))]))
    (.seq (.loop (.block body) .ne) (.seq (.block epilogue) (.block [.vop .vzeroupper])))

/-! ## Whole blocks of data -/

/-- `r11`: a mask of the lanes of a block, `2 ^ (r15 / 8) - 1`. -/
def laneMask : List Instr :=
  [.mov .r11 (.imm 1), .mov .rcx (.reg .r15), .shift .shr .rcx 3, .shiftCl .shl .r11, .alu .sub .r11 (.imm 1)]

/-- The block of data at `r13` into the lines: its rows to `zmm9`–`zmm13`, the
lanes `r11` says (the bits of a row's mask above the fifth only load more of
the block, to quadwords nothing reads), then each line's quadwords of them,
through `zmm14`, into the line. -/
def xorBlock : List Instr :=
  ((List.range 5).flatMap fun y =>
    [.mov .r10 (.reg .r11)] ++ (if y = 0 then [] else [.shift .shr .r10 (5 * y)]) ++
      [.kLoad .r10 (xr (9 + y)) { base := .r13, disp := ((40 * y : Nat) : Int) }]) ++
  ((List.range 5).flatMap fun r => (gather 14 fun x => 9 + Y r x) ++ [.xor r r 14]).map Op.instr

/-- A block of data into the state, and `rcx` for the next rounds. -/
def absorbBlock : List Instr :=
  xorBlock ++ ([.alu .add .r13 (.reg .r15), .alu .sub .r14 (.reg .r15), .mov .rcx (.imm (-192))] : List Instr)

/-- The rounds, then a block of data if there is a whole one: `rcx` is 0 (and ZF set) if there is not. -/
def blocksBody : Prog isa :=
  .seq (.loop (.block body) .ne) (.seq (.block [.alu .cmp .r14 (.reg .r15)])
    (.seq (.ite .b (.block []) (.block absorbBlock)) (.block [.alu .test .rcx (.reg .rcx)])))

/-- `vg_keccak_absorb_blocks_avx512_lines`: as `absorbBlocks` of `Zmm`
(`Impl/Sha3/X86_64/Zmm.lean`): it permutes the state at `rdi`, then absorbs the
whole blocks of `r15` bytes of the `r14` bytes of data at `r13`, with the state
in registers from one block to the next, and leaves the data after them in
`r13` and `r14`. It writes `r10`, `r11` too, and otherwise keeps to
`permute`'s interface. -/
def absorbBlocks : Prog isa :=
  .seq (.block laneMask) (.seq (.block (prologue ++ [.mov .rcx (.imm (-192))])) (.seq (.loop blocksBody .ne)
    (.seq (.block epilogue) (.block [.vop .vzeroupper]))))

end VG.Impl.Sha3.X86_64.Lines
