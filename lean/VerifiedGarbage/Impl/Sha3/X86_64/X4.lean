module

public import VerifiedGarbage.Impl.Sha3.X86_64.X4Reg

/-!
# Keccak-f[1600] on four states at once: x86-64 with AVX2

Four states in one buffer of 800 bytes, interleaved: lane `j` of state `k`
is the `u64` at byte `32 j + 8 k`, so that lane `j` of the four is one
256-bit value, and each instruction on `ymm` registers computes the same on
the four states, one in each 64-bit element.

`permute4` is called (`permute4C`: one function for all its callers) with
`rdi` pointing at the states, `rsi` at a second buffer of 800 bytes, `rdx` at
a table of the 24 round constants, each in the four elements of a `u256` (768
bytes; `rcTable` stores it, through `rax` and `ymm0`), and `rcx` past its end.
`permute4M` runs two rounds per iteration of its loop, the first from the
buffer at `rdi` to the one at `rsi`, the second back.

Between rounds, the last plane of the states (lanes 20 to 24) is in
`ymm5`–`ymm9` and not in the buffer, and the five column parities `C[x]` (θ)
are in `ymm0`–`ymm4`; `start` loads them, and `finish` stores the last plane.
A round computes `D[x] = ROTL¹(C[x + 1]) ⊕ C[x - 1]`; then, for each plane `y`
of the output, the five lanes `B[x]` of `π(ρ(θ(A)))` in that plane (a rotation
left by `n` is `vpsllq`, `vpsrlq` by `64 - n` and `vpor`; by one, `vpaddq` of
the register with itself is the left shift), and `B[x] ⊕ (¬B[x+1] ∧ B[x+2])`
(χ, and ι for lane 0, from the table), which it stores but for the last plane;
and the column parities of the output. `rounds` is two such rounds in one
list, in the order of a list scheduler for a core with two shifts and four
other vector operations per cycle, and with the registers it left each value.
It (`permute4M`) writes only `rdx`, the flags and `ymm0`–`ymm15`.

`permute4 true` is `X4R.permute4R` (`X4Reg.lean`) instead, with the same
interface, which keeps the four states in the thirty-two registers of
AVX-512VL for the 24 rounds.

Every address is a pointer plus a constant, and the only branch is the
round loop's, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.X4

open VG.X86_64
open VG.Impl.Sha3 (rhoOff piSrc)

/-- `op d, a, b` on 256 bits. -/
def vb (op : VBinOp) (d a b : XReg) : Instr := .vop (.vbin op .l256 d a b)

/-- `op d, a, n` (a shift of each 64-bit element) on 256 bits. -/
def vsh (op : XShiftOp) (d a : XReg) (n : Nat) : Instr := .vop (.vshift op .l256 d a (BitVec.ofNat 8 n))

/-- `op d, a, [b + 32 i]` on 256 bits. -/
def vbl (op : VBinOp) (d a : XReg) (b : Reg) (i : Nat) : Instr := .vbinLoad op .l256 d a (at_ b (32 * i))

/-- `r` to lane `i` of the four states at `b`. -/
def st (b : Reg) (i : Nat) (r : XReg) : Instr := .vmovdquStore .l256 (at_ b (32 * i)) r

/-- `ymm i`, for `i < 16`. -/
def xreg (i : Nat) : XReg :=
  match i with
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3 | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11 | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14
  | _ => .xmm15

/-- The two buffers of four states. -/
inductive Buf
  /-- The states at `rdi`. -/
  | fst
  /-- The second buffer, at `rsi`. -/
  | snd
  deriving DecidableEq

/-- The pointer to a buffer. -/
def Buf.reg : Buf → Reg
  | .fst => .rdi
  | .snd => .rsi

/-- The instructions of a round, on the registers of the given numbers, and
lanes of the buffers. -/
inductive Op
  /-- `d := a ⊕ b`. -/
  | xor (d a b : Nat)
  /-- `d := ¬a ∧ b`. -/
  | andn (d a b : Nat)
  /-- `d := a ∨ b`. -/
  | or (d a b : Nat)
  /-- `d := 2 a`, a shift by one. -/
  | dbl (d a : Nat)
  /-- `d := a << n`. -/
  | shl (d a n : Nat)
  /-- `d := a >> n`. -/
  | shr (d a n : Nat)
  /-- `d :=` lane `i` of `b`. -/
  | ld (d : Nat) (b : Buf) (i : Nat)
  /-- `d := a ⊕` lane `i` of `b`. -/
  | xorM (d a : Nat) (b : Buf) (i : Nat)
  /-- `d := a ⊕` the round constant at `rdx + 32 r`. -/
  | rc (d a r : Nat)
  /-- Lane `i` of `b := a`. -/
  | st (b : Buf) (i a : Nat)

def Op.instr : Op → Instr
  | .xor d a b => vb .vpxor (xreg d) (xreg a) (xreg b)
  | .andn d a b => vb .vpandn (xreg d) (xreg a) (xreg b)
  | .or d a b => vb .vpor (xreg d) (xreg a) (xreg b)
  | .dbl d a => vb .vpaddq (xreg d) (xreg a) (xreg a)
  | .shl d a n => vsh .psllq (xreg d) (xreg a) n
  | .shr d a n => vsh .psrlq (xreg d) (xreg a) n
  | .ld d b i => .vmovdquLoad .l256 (xreg d) (at_ b.reg (32 * i))
  | .xorM d a b i => vbl .vpxor (xreg d) (xreg a) b.reg i
  | .rc d a r => vbl .vpxor (xreg d) (xreg a) .rdx r
  | .st b i a => X4.st b.reg i (xreg a)

/-- The column parities of the states at `rdi` to `ymm0`–`ymm4`, and their
last planes to `ymm5`–`ymm9`. -/
def start : List Op :=
  (List.range 5).flatMap (fun x =>
    ([.ld x .fst x, .xorM x x .fst (x + 5), .xorM x x .fst (x + 10), .xorM x x .fst (x + 15), .xorM x x .fst (x + 20)] : List Op)) ++
    (List.range 5).map fun x => .ld (5 + x) .fst (20 + x)

/-- Two rounds. -/
def rounds : List Op :=
  [.shr 12 2 63, .shr 10 3 63, .dbl 11 3, .dbl 14 2, .xor 13 10 1, .xor 12 12 0, .shr 15 4 63,
    .shr 10 1 63, .xor 15 15 2, .xor 13 13 11, .xor 11 12 14, .dbl 12 1, .xor 10 10 4, .dbl 14 4,
    .xorM 4 11 .fst 6, .shr 1 0 63, .xor 14 15 14, .xor 15 1 3, .xor 10 10 12, .dbl 12 0, .xor 12 15 12,
    .xorM 15 13 .fst 12, .xorM 1 14 .fst 18, .shl 2 4 44, .xor 9 12 9, .shr 3 4 20, .xorM 4 10 .fst 0,
    .or 0 3 2, .shr 3 15 21, .shl 15 15 43, .or 15 3 15, .xorM 2 14 .fst 3, .shl 3 1 21, .shr 1 1 43,
    .or 1 1 3, .shl 3 9 14, .shr 9 9 50, .or 3 9 3, .andn 9 0 15, .xor 9 9 4, .rc 9 9 0, .st .snd 0 9,
    .andn 9 15 1, .xor 9 9 0, .st .snd 1 9, .andn 9 1 3, .xor 15 9 15, .st .snd 2 15, .xor 15 13 7,
    .andn 7 4 0, .andn 0 3 4, .xorM 9 11 .fst 16, .xor 4 0 1, .xor 3 7 3, .xorM 7 12 .fst 9, .shr 1 15 3,
    .st .snd 3 4, .shl 15 15 61, .xorM 0 10 .fst 10, .or 15 1 15, .st .snd 4 3, .shl 1 2 28, .shr 4 2 36,
    .or 1 4 1, .shl 3 9 45, .shr 2 9 19, .or 2 2 3, .shl 9 0 3, .shr 0 0 61, .andn 4 15 1, .or 9 0 9,
    .xor 3 4 2, .shr 4 7 44, .shl 0 7 20, .or 7 4 0, .st .snd 8 3, .xorM 4 14 .fst 13, .xorM 0 12 .fst 19,
    .andn 3 7 9, .xor 3 3 1, .st .snd 5 3, .andn 3 9 2, .xor 3 3 7, .andn 7 1 7, .st .snd 6 3, .andn 1 2 15,
    .xor 15 7 15, .xor 5 10 5, .xorM 3 13 .fst 7, .xor 7 1 9, .st .snd 9 15, .xorM 15 11 .fst 1, .shl 2 0 8,
    .shr 0 0 56, .st .snd 7 7, .or 1 0 2, .shl 7 5 18, .shr 2 5 46, .or 0 2 7, .dbl 7 15, .shr 15 15 63,
    .shl 9 4 25, .or 15 15 7, .shr 5 4 39, .shr 4 3 58, .andn 7 1 0, .or 5 5 9, .shl 9 3 6,
    .xorM 3 12 .fst 4, .or 2 4 9, .xor 9 7 5, .xorM 7 13 .fst 17, .st .snd 12 9, .xorM 4 11 .fst 11,
    .andn 9 2 5, .xor 9 9 15, .st .snd 10 9, .andn 5 5 1, .xor 5 5 2, .st .snd 11 5, .xor 8 14 8,
    .andn 2 15 2, .andn 15 0 15, .xorM 9 10 .fst 5, .xor 15 15 1, .xor 0 2 0, .shl 2 7 15, .shr 7 7 49,
    .or 7 7 2, .st .snd 13 15, .shr 15 3 37, .shl 3 3 27, .or 15 15 3, .shr 5 8 8, .st .snd 14 0,
    .shl 8 8 56, .or 3 5 8, .shr 5 4 54, .shl 1 4 10, .or 8 5 1, .shr 4 9 28, .shl 1 9 36, .andn 9 3 15,
    .or 1 4 1, .xor 2 9 7, .andn 0 7 3, .andn 5 8 7, .xor 0 0 8, .andn 9 1 8, .xorM 13 13 .fst 2,
    .xor 8 5 1, .st .snd 18 2, .andn 7 15 1, .xor 15 9 15, .xorM 4 2 .snd 3, .xorM 5 8 .snd 1, .st .snd 16 8,
    .xor 1 7 3, .xorM 3 0 .snd 2, .xorM 9 15 .snd 0, .st .snd 17 0, .shl 8 13 62, .xorM 0 4 .snd 8,
    .xorM 5 5 .snd 6, .st .snd 19 1, .xorM 2 1 .snd 4, .xorM 4 3 .snd 7, .st .snd 15 15, .xor 15 11 6,
    .shr 11 13 2, .xorM 10 10 .fst 15, .shl 13 15 2, .shr 15 15 62, .or 11 11 8, .xorM 12 12 .fst 14,
    .xorM 14 14 .fst 8, .or 15 15 13, .shr 13 10 23, .shl 10 10 41, .xorM 3 4 .snd 12, .xorM 8 9 .snd 5,
    .shr 7 14 9, .or 13 13 10, .shl 10 14 55, .xorM 14 0 .snd 13, .shr 4 12 25, .or 10 7 10,
    .shl 12 12 39, .xorM 6 2 .snd 9, .or 12 4 12, .andn 4 13 15, .xorM 2 5 .snd 11, .xorM 9 8 .snd 10,
    .xor 7 4 12, .andn 8 10 12, .xorM 1 6 .snd 14, .andn 12 12 13, .xor 6 3 7, .xor 4 12 10,
    .andn 10 11 10, .xor 12 8 11, .andn 11 15 11, .xor 15 10 15, .xor 10 9 12, .xor 5 2 4,
    .xor 13 11 13, .shr 9 6 63, .dbl 11 6, .xor 2 1 15, .xor 14 14 13, .xor 1 9 10, .shr 3 2 63,
    .shr 0 10 63, .xor 11 1 11, .xor 8 3 6, .dbl 10 10, .dbl 6 14, .xor 3 0 14, .shr 14 14 63,
    .xorM 9 11 .snd 6, .shr 0 5 63, .xor 10 3 10, .xor 14 14 5, .dbl 1 5, .xor 5 0 2, .xor 14 14 6,
    .xor 1 5 1, .dbl 2 2, .xor 15 10 15, .xor 6 8 2, .xorM 3 14 .snd 12, .shr 2 9 20, .shl 9 9 44,
    .or 2 2 9, .xorM 9 6 .snd 18, .shl 5 15 14, .shr 15 15 50, .or 15 15 5, .shr 8 3 21, .shl 3 3 43,
    .xorM 0 1 .snd 0, .or 8 8 3, .xorM 5 6 .snd 3, .shl 3 9 21, .shr 9 9 43, .or 3 9 3, .andn 9 2 8,
    .xor 9 9 0, .rc 9 9 1, .st .fst 0 9, .andn 9 8 3, .xor 9 9 2, .st .fst 1 9, .andn 9 3 15, .xor 8 9 8,
    .st .fst 2 8, .xor 7 14 7, .andn 2 0 2, .andn 0 15 0, .xorM 9 11 .snd 16, .xor 8 0 3, .xor 15 2 15,
    .xorM 0 1 .snd 10, .xorM 2 10 .snd 9, .st .fst 3 8, .shl 8 9 45, .st .fst 4 15, .shr 15 9 19, .shr 9 2 44,
    .or 15 15 8, .shl 8 2 20, .shl 2 0 3, .or 8 9 8, .shr 3 0 61, .shr 0 7 3, .or 9 3 2, .shl 2 7 61,
    .shl 3 5 28, .or 2 0 2, .shr 0 5 36, .andn 7 8 9, .or 3 0 3, .xorM 5 6 .snd 13, .xor 7 7 3,
    .st .fst 5 7, .xor 12 1 12, .xorM 0 11 .snd 1, .andn 7 9 15, .xor 7 7 8, .st .fst 6 7, .andn 7 15 2,
    .xor 7 7 9, .st .fst 7 7, .andn 7 3 8, .andn 8 2 3, .xorM 9 14 .snd 7, .xor 15 8 15, .xor 3 7 2,
    .dbl 8 0, .shr 2 0 63, .or 7 2 8, .st .fst 8 15, .xorM 15 10 .snd 19, .shr 2 12 46, .shl 12 12 18,
    .or 12 2 12, .st .fst 9 3, .shr 3 9 58, .shl 8 9 6, .xorM 2 10 .snd 4, .or 3 3 8, .shl 9 15 8,
    .shr 15 15 56, .andn 0 12 7, .or 15 15 9, .shl 8 5 25, .shr 5 5 39, .or 5 5 8, .xor 9 0 15,
    .xorM 8 14 .snd 17, .st .fst 13 9, .xorM 9 1 .snd 5, .andn 0 3 5, .xor 0 0 7, .st .fst 10 0, .andn 0 5 15,
    .xor 0 0 3, .andn 3 7 3, .st .fst 11 0, .xor 13 6 13, .andn 15 15 12, .xor 12 3 12, .xorM 7 11 .snd 11,
    .st .fst 14 12, .xor 15 15 5, .shl 12 8 15, .shr 8 8 49, .or 12 8 12, .st .fst 12 15, .shl 15 13 56,
    .shr 13 13 8, .or 15 13 15, .shl 13 9 36, .shr 0 9 28, .or 13 0 13, .shr 9 2 37, .shl 5 2 27,
    .andn 2 12 15, .or 0 9 5, .shl 9 7 10, .shr 3 7 54, .or 7 3 9, .andn 8 15 0, .andn 5 0 13,
    .xor 15 5 15, .xor 3 8 12, .andn 12 7 12, .xor 5 2 7, .andn 2 13 7, .xor 12 12 13, .xorM 13 14 .snd 2,
    .xorM 14 15 .fst 4, .st .fst 19 15, .xor 15 2 0, .xorM 0 3 .fst 3, .st .fst 18 3, .xorM 3 5 .fst 2,
    .xorM 14 14 .fst 9, .xorM 8 12 .fst 1, .st .fst 16 12, .shl 12 13 62, .st .fst 17 5, .xorM 9 15 .fst 0,
    .xorM 7 0 .fst 8, .st .fst 15 15, .xor 11 11 4, .xorM 15 1 .snd 15, .xorM 4 6 .snd 8, .shr 13 13 2,
    .xorM 10 10 .snd 14, .shl 6 11 2, .or 12 13 12, .xorM 13 8 .fst 6, .xorM 3 3 .fst 7, .shr 8 15 23,
    .xorM 0 9 .fst 5, .shl 15 15 41, .or 15 8 15, .shr 1 4 9, .shl 4 4 55, .xorM 14 14 .fst 14, .or 5 1 4,
    .shr 11 11 62, .shr 2 10 25, .xorM 4 3 .fst 12, .or 11 11 6, .shl 10 10 39, .xorM 0 0 .fst 10,
    .xorM 1 7 .fst 13, .or 10 2 10, .xorM 13 13 .fst 11, .andn 6 11 12, .andn 2 12 5, .xor 9 2 11,
    .andn 11 15 11, .xor 8 6 15, .andn 15 10 15, .xor 7 11 10, .xor 6 15 5, .andn 10 5 10, .xor 3 1 8,
    .xor 1 13 6, .xor 5 10 12, .xor 2 4 7, .xor 4 14 9, .xor 0 0 5]

/-- The last planes back to the states at `rdi`. -/
def finish : List Op := (List.range 5).map fun x => .st .fst (20 + x) (5 + x)

/-- An iteration: two rounds, and the next round constants (setting ZF after the last). -/
def body : List Instr :=
  rounds.map Op.instr ++ [.alu .add .rdx (.imm 64), .alu .cmp .rdx (.reg .rcx)]

/-- The 24 rounds on the four states at `rdi`, with the table at `rdx` and
its end in `rcx`. -/
def permute4M : Prog isa :=
  .seq (.block (start.map Op.instr)) (.seq (.loop (.block body) .ne) (.block (finish.map Op.instr)))

/-- `permute4M`, or with `fast` (AVX-512VL) `X4R.permute4R`. -/
def permute4 (fast : Bool := false) : Prog isa := bif fast then X4R.permute4R else permute4M

/-- A call of `permute4`. -/
def permute4C (fast : Bool := false) : Prog isa :=
  .call (bif fast then "vg_keccak_f1600x4_avx512vl" else "vg_keccak_f1600x4_avx2") (permute4 fast)

/-- A call of `X4R.permute8R`, the permutation of eight states. -/
def permute8C : Prog isa := .call "vg_keccak_f1600x8_avx512" X4R.permute8R

/-- The permutation of eight states (`w`), or of four (with `fast`,
AVX-512VL's). -/
def permuteN (w : Bool) (fast : Bool := false) : Prog isa := bif w then X4R.permute8R else permute4 fast

/-- A call of `permuteN`. -/
def permuteNC (w : Bool) (fast : Bool := false) : Prog isa := bif w then permute8C else permute4C fast

/-- The table of the round constants from lane `i` at `b` (byte `32 i`),
each in the four elements, through `rax` and `ymm0`. -/
def rcTable (b : Reg) (i : Nat) : List Instr :=
  (List.range 24).flatMap fun k =>
    [.movImm64 .rax (Spec.Sha3.RC k), .vop (.vmovq .xmm0 .rax), .vop (.vpbroadcastq .l256 .xmm0 .xmm0),
      st b (i + k) .xmm0]

/-! ## The output -/

/-- Lanes `i` to `i + 3` of the four states at `p + so`, those of state `k` to `d + o + st k + 8 i`:
the transpose of four rows of four quadwords. -/
def tr4 (p d : Reg) (so o st i : Nat) : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ p (so + 32 * i)), .vmovdquLoad .l256 .xmm1 (at_ p (so + 32 * (i + 2))),
    .vbinLoad .vpunpcklqdq .l256 .xmm2 .xmm0 (at_ p (so + 32 * (i + 1))),
    .vbinLoad .vpunpckhqdq .l256 .xmm0 .xmm0 (at_ p (so + 32 * (i + 1))),
    .vbinLoad .vpunpcklqdq .l256 .xmm3 .xmm1 (at_ p (so + 32 * (i + 3))),
    .vbinLoad .vpunpckhqdq .l256 .xmm1 .xmm1 (at_ p (so + 32 * (i + 3))),
    .vop (.vperm2i128 .xmm4 .xmm2 .xmm3 0x20), .vop (.vperm2i128 .xmm2 .xmm2 .xmm3 0x31),
    .vop (.vperm2i128 .xmm3 .xmm0 .xmm1 0x20), .vop (.vperm2i128 .xmm0 .xmm0 .xmm1 0x31),
    .vmovdquStore .l256 (at_ d (o + (st * 0 + 8 * i))) .xmm4, .vmovdquStore .l256 (at_ d (o + (st * 2 + 8 * i))) .xmm2,
    .vmovdquStore .l256 (at_ d (o + (st * 1 + 8 * i))) .xmm3, .vmovdquStore .l256 (at_ d (o + (st * 3 + 8 * i))) .xmm0]

/-- The first `4 g + 1` lanes of the four states at `p + so`, those of state `k` to `d + o + st k`:
four lanes at a time in `ymm0`–`ymm4`, and the last through `rax`. -/
def unzip4 (p d : Reg) (so o st g : Nat) : List Instr :=
  (List.range g).flatMap (fun j => tr4 p d so o st (4 * j)) ++ (List.range 4).flatMap fun k =>
    [.mov .rax (.mem (at_ p (so + (32 * (4 * g) + 8 * k)))), .store (at_ d (o + (st * k + 8 * (4 * g)))) .rax]

end VG.Impl.Sha3.X86_64.X4
