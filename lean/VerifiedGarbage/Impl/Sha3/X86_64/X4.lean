module

public import VerifiedGarbage.Impl.Sha3.X86_64.X4Reg

/-!
# Keccak-f[1600] on four states at once: x86-64 with AVX2

Four states in one buffer of 800 bytes, interleaved: lane `j` of state `k`
is the `u64` at byte `32 j + 8 k`, so that lane `j` of the four is one
256-bit value, and each instruction on `ymm` registers computes the same on
the four states, one in each 64-bit element.

`permute4` is called (`permute4C`: one function for all its callers) with
`rdi` pointing at the states and `rsi` at a second buffer of 800 bytes. It
loads the round constants from `tab`. `permute4M` runs two rounds per
iteration of its loop, the first from the buffer at `rdi` to the one at
`rsi`, the second back. The lanes that the first gives are rotated right by
28, which makes four rotations of each round ones by whole bytes, a `vpshufb`
each; the masks are kept in lanes 20 to 23 of the buffer at `rsi`.

Between rounds, the last plane of the states (lanes 20 to 24) is in
`ymm5`–`ymm9` and not in the buffer, and the five column parities `C[x]` (θ)
are in `ymm0`–`ymm4`; `start` loads them, and `finish` stores the last plane.
A round computes `D[x] = ROTL¹(C[x + 1]) ⊕ C[x - 1]`; then, for each plane `y`
of the output, the five lanes `B[x]` of `π(ρ(θ(A)))` in that plane (a rotation
left by `n` is `vpsllq`, `vpsrlq` by `64 - n` and `vpor`; by one, `vpaddq` of
the register with itself is the left shift), and `B[x] ⊕ (¬B[x+1] ∧ B[x+2])`
(χ, and ι for lane 0), which it stores but for the last plane;
and the column parities of the output. `rounds` is two such rounds in one
list, in the order of a list scheduler for a core with two shifts and four
other vector operations per cycle, and with the registers it left each value.
It (`permute4M`) writes only `rax`, `rdx`, the flags and `ymm0`–`ymm15`.

`permute4 true` is `X4R.permute4R` (`X4Reg.lean`) instead, with the same
interface, which keeps the four states in the thirty-two registers of
AVX-512VL for the 24 rounds.

Every address is a pointer plus a constant or, in the table, the round's,
and the only branch is the round loop's, so only the pointers can affect
timing.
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

/-- The rotation, to the right, that the lanes a round of parity `r` gives have (`rounds`). -/
def rowRot (r : Nat) : Nat := if r % 2 = 0 then 28 else 0

/-- Mask `m` rotates each lane right by so many bits. -/
def mskRot (m : Nat) : Nat := [56, 8, 48, 16].getD m 0

/-- The quadwords of the four masks of `vpshufb`, the low and the high of each. -/
def mskQ : List (BitVec 64) :=
  [0x0605040302010007, 0x0e0d0c0b0a09080f, 0x0007060504030201, 0x080f0e0d0c0b0a09,
    0x0504030201000706, 0x0d0c0b0a09080f0e, 0x0100070605040302, 0x09080f0e0d0c0b0a]

/-- The name of `tab`. -/
def tabName : String := "VG_KECCAK_RC_X4"

/-- The round constants, each rotated by `rowRot` and in the four elements of
a row of 32 bytes, and then the four masks, each in both halves of a row. -/
def tab : List (BitVec 64) :=
  (List.range 24).flatMap (fun r => List.replicate 4 ((Spec.Sha3.RC r).rotateRight (rowRot r))) ++
    (List.range 4).flatMap fun m =>
      [mskQ.getD (2 * m) 0, mskQ.getD (2 * m + 1) 0, mskQ.getD (2 * m) 0, mskQ.getD (2 * m + 1) 0]

/-- Row `r` of the round constants, from the one that is `rax` bytes before their end. -/
def rcRow (r : Nat) : MemOp := { base := .rdx, index := some .rax, disp := ((768 + 32 * r : Nat) : Int) }

/-- The row of mask `m`. -/
def mskRow (m : Nat) : MemOp := at_ .rdx (768 + 32 * m)

/-- `rdx` to the table, and `rax` to its first row. -/
def tabInit : List Instr := [.leaSym .rdx tabName, .mov .rax (.imm (-768))]

/-- To the row after the next (setting ZF after the last). -/
def tabNext : List Instr := [.alu .add .rax (.imm 64)]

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
  /-- `d :=` row `r` of the round constants (`rcRow`). -/
  | rc (d r : Nat)
  /-- `d :=` `vpshufb` mask `m` (`mskRow`). -/
  | msk (d m : Nat)
  /-- `d := a`, its bytes permuted by mask `m`, which is at lane `20 + m` of `snd`. -/
  | shuf (d a m : Nat)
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
  | .rc d r => .vmovdquTbl (xreg d) (rcRow r) tabName tab
  | .msk d m => .vmovdquTbl (xreg d) (mskRow m) tabName tab
  | .shuf d a m => vbl .vpshufb (xreg d) (xreg a) .rsi (20 + m)
  | .st b i a => X4.st b.reg i (xreg a)

/-- The column parities of the states at `rdi` to `ymm0`–`ymm4`, and their
last planes to `ymm5`–`ymm9`. -/
def start : List Op :=
  (List.range 5).flatMap (fun x =>
    ([.ld x .fst x, .xorM x x .fst (x + 5), .xorM x x .fst (x + 10), .xorM x x .fst (x + 15), .xorM x x .fst (x + 20)] : List Op)) ++
    (List.range 5).map fun x => .ld (5 + x) .fst (20 + x)

/-- The masks to lanes 20 to 23 of the second buffer. -/
def masks : List Op := (List.range 4).flatMap fun m => ([.msk 10 m, .st .snd (20 + m) 10] : List Op)

/-- Two rounds. -/
def rounds : List Op :=
  [.shr 12 3 63, .shr 14 4 63, .dbl 13 4, .dbl 15 3, .xor 14 14 2, .xor 12 12 1, .shr 11 1 63, .xor 11 11 4,
    .xor 15 12 15, .xor 10 14 13, .dbl 14 1, .xor 12 11 14, .shr 11 2 63, .dbl 14 2, .shr 13 0 63,
    .xor 13 13 3, .xor 11 11 0, .dbl 0 0, .xorM 3 12 .fst 0, .xor 14 11 14, .xor 13 13 0, .xorM 11 10 .fst 18,
    .xorM 0 15 .fst 12, .xor 2 13 9, .xorM 9 14 .fst 6, .shr 1 3 28, .shl 4 3 36, .or 4 1 4, .xor 1 15 7,
    .shr 3 11 7, .shuf 9 9 2, .shl 7 0 15, .shr 0 0 49, .or 7 0 7, .shl 11 11 57, .or 11 3 11, .shr 0 2 14,
    .shl 3 2 50, .or 0 0 3, .xorM 3 14 .fst 16, .andn 2 7 11, .xor 2 2 9, .st .snd 1 2, .andn 2 11 0,
    .xor 2 2 7, .st .snd 2 2, .andn 2 0 4, .xor 11 2 11, .st .snd 3 11, .andn 11 9 7, .andn 9 4 9,
    .xorM 2 13 .fst 9, .xor 11 11 4, .xor 0 9 0, .xorM 4 12 .fst 10, .shl 9 1 33, .st .snd 4 0, .shr 0 1 31,
    .shuf 1 2 1, .shr 2 3 47, .rc 7 0, .or 9 0 9, .xor 11 11 7, .shl 7 3 17, .xorM 3 10 .fst 3, .or 0 2 7,
    .st .snd 0 11, .xor 11 12 5, .xorM 7 13 .fst 19, .xorM 5 14 .fst 1, .shl 2 4 39, .shr 4 4 25, .or 4 4 2,
    .andn 2 1 4, .xor 2 2 3, .st .snd 5 2, .andn 2 4 0, .xor 2 2 1, .st .snd 6 2, .andn 2 0 9, .xor 4 2 4,
    .st .snd 7 4, .andn 1 3 1, .andn 2 9 3, .xorM 3 10 .fst 13, .xor 4 2 0, .xor 2 1 9, .xorM 1 13 .fst 4,
    .xorM 9 15 .fst 7, .st .snd 8 4, .shr 0 7 20, .st .snd 9 2, .shl 4 7 44, .xorM 7 15 .fst 17, .shl 2 5 37,
    .or 4 0 4, .shr 5 5 27, .or 2 5 2, .xor 5 10 8, .shr 8 11 10, .shl 0 9 42, .shr 9 9 22, .or 9 9 0,
    .shl 0 3 61, .shr 3 3 3, .or 0 3 0, .shl 11 11 54, .or 11 8 11, .xorM 3 14 .fst 11, .andn 8 9 0,
    .xor 8 8 2, .st .snd 10 8, .andn 8 0 4, .xor 8 8 9, .st .snd 11 8, .andn 8 4 11, .xor 8 8 0, .st .snd 12 8,
    .andn 0 2 9, .andn 2 11 2, .xorM 8 12 .fst 5, .xor 2 2 4, .xor 11 0 11, .shl 9 7 51, .shr 4 7 13,
    .or 9 4 9, .st .snd 13 2, .shuf 4 8 0, .shl 0 5 28, .shr 2 5 36, .or 0 2 0, .st .snd 14 11, .shr 11 1 1,
    .shl 5 1 63, .or 11 11 5, .shr 5 3 18, .shl 3 3 46, .xorM 15 15 .fst 2, .or 2 5 3, .andn 3 9 0,
    .xorM 12 12 .fst 15, .xorM 10 10 .fst 8, .xor 8 3 2, .xorM 13 13 .fst 14, .andn 5 0 11, .andn 7 4 2,
    .xor 1 5 9, .andn 5 2 9, .xor 9 7 11, .xor 14 14 6, .st .snd 17 8, .andn 11 11 4, .xor 3 5 4,
    .xorM 4 8 .snd 2, .xorM 8 1 .snd 3, .st .snd 18 1, .xor 11 11 0, .xorM 6 9 .snd 0, .xorM 1 3 .snd 1,
    .shl 0 15 34, .st .snd 16 3, .xorM 7 4 .snd 7, .xorM 3 8 .snd 8, .shr 15 15 30, .shr 5 12 51,
    .st .snd 19 11, .or 15 15 0, .xorM 11 11 .snd 4, .shl 12 12 13, .xorM 1 1 .snd 6, .st .snd 15 9,
    .shl 9 14 38, .or 12 5 12, .shr 14 14 26, .xorM 8 6 .snd 5, .shr 5 13 53, .or 14 14 9, .shl 13 13 11,
    .xorM 11 11 .snd 9, .shl 0 10 27, .or 13 5 13, .shr 10 10 37, .andn 4 12 14, .or 10 10 0,
    .xorM 9 7 .snd 12, .andn 0 14 15, .xorM 7 3 .snd 13, .xorM 2 1 .snd 11, .xor 4 4 13, .xorM 6 8 .snd 10,
    .xor 3 0 12, .andn 12 13 12, .xorM 11 11 .snd 14, .andn 13 10 13, .xor 5 7 3, .xor 12 12 10,
    .andn 10 15 10, .xor 15 13 15, .xor 13 9 4, .xor 14 10 14, .xor 10 6 15, .shr 9 5 63, .shr 0 13 63,
    .xor 2 2 12, .xor 11 11 14, .xor 0 0 10, .dbl 8 5, .xor 6 9 2, .dbl 1 13, .shr 7 2 63, .xor 8 6 8,
    .xor 0 0 1, .xor 7 7 11, .dbl 6 2, .xor 7 7 6, .shr 9 11 63, .dbl 11 11, .shr 2 10 63, .xor 13 9 13,
    .xor 9 2 5, .dbl 10 10, .xorM 5 8 .snd 12, .xor 2 13 11, .xor 11 9 10, .xorM 10 0 .snd 6,
    .xorM 13 7 .snd 0, .xor 14 11 14, .xorM 6 2 .snd 18, .shr 1 5 57, .shl 9 13 28, .shr 13 13 36, .or 13 13 9,
    .shuf 10 10 0, .shl 5 5 7, .or 5 1 5, .xor 9 8 4, .shl 4 6 49, .shr 6 6 15, .or 6 6 4, .shl 1 14 42,
    .shr 14 14 22, .or 14 14 1, .xorM 1 0 .snd 16, .andn 4 5 6, .xor 4 4 10, .st .fst 1 4, .andn 4 6 14,
    .xor 4 4 5, .st .fst 2 4, .andn 4 14 13, .xor 6 4 6, .st .fst 3 6, .andn 6 10 5, .andn 10 13 10,
    .xorM 4 2 .snd 3, .xor 13 6 13, .xor 10 10 14, .xorM 14 11 .snd 9, .xorM 5 7 .snd 10, .st .fst 4 10,
    .shuf 10 4 1, .shl 6 1 9, .rc 4 1, .xor 13 13 4, .st .fst 0 13, .shuf 13 14 3, .shr 14 1 55, .xor 15 7 15,
    .xorM 4 11 .snd 19, .or 14 14 6, .xorM 1 8 .snd 7, .shl 6 5 31, .shr 5 5 33, .or 5 5 6, .shl 6 9 25,
    .shr 9 9 39, .or 9 9 6, .andn 6 13 5, .xor 6 6 10, .st .fst 5 6, .andn 6 5 14, .xor 6 6 13, .st .fst 6 6,
    .andn 6 14 9, .xor 5 6 5, .st .fst 7 5, .andn 13 10 13, .andn 10 9 10, .xorM 6 2 .snd 13, .xor 10 10 14,
    .xor 13 13 9, .xorM 14 0 .snd 1, .xorM 9 0 .snd 11, .st .fst 8 10, .xorM 10 11 .snd 4, .st .fst 9 13,
    .xorM 13 8 .snd 17, .shl 5 14 29, .shr 14 14 35, .or 14 14 5, .shl 5 1 34, .shr 1 1 30, .or 1 1 5,
    .shl 5 6 53, .shr 6 6 11, .or 6 6 5, .shl 5 4 36, .shr 4 4 28, .or 5 4 5, .shl 4 15 46, .shr 15 15 18,
    .or 15 15 4, .andn 4 1 6, .xor 4 4 14, .st .fst 10 4, .andn 4 6 5, .xor 4 4 1, .st .fst 11 4, .andn 4 5 15,
    .xor 6 4 6, .st .fst 12 6, .xor 3 2 3, .andn 4 14 1, .andn 14 15 14, .xorM 6 7 .snd 5, .xor 15 4 15,
    .xor 14 14 5, .shl 4 9 38, .shr 5 9 26, .or 9 5 4, .st .fst 14 15, .shr 15 10 9, .shl 10 10 55,
    .or 15 15 10, .st .fst 13 14, .shr 10 3 44, .shl 14 3 20, .xorM 5 8 .snd 2, .or 14 10 14, .shl 10 13 43,
    .shr 13 13 21, .xorM 11 11 .snd 14, .or 10 13 10, .andn 13 14 15, .xorM 3 7 .snd 15, .xorM 2 2 .snd 8,
    .xor 13 13 10, .andn 4 10 14, .andn 10 9 10, .andn 8 6 9, .xor 4 4 9, .xor 10 10 6, .andn 7 15 6,
    .xor 15 8 15, .st .fst 18 13, .xor 14 7 14, .xorM 13 13 .fst 3, .xorM 6 4 .fst 2, .xor 12 0 12,
    .st .fst 16 10, .xorM 9 14 .fst 4, .xorM 10 10 .fst 1, .st .fst 17 4, .shl 8 11 3, .shr 11 11 61,
    .or 11 11 8, .xorM 1 15 .fst 0, .xorM 13 13 .fst 8, .st .fst 19 14, .shl 14 5 26, .xorM 10 10 .fst 6,
    .shr 5 5 38, .xorM 7 6 .fst 7, .st .fst 15 15, .shr 15 3 59, .or 14 5 14, .shl 6 12 30, .shr 12 12 34,
    .xorM 0 1 .fst 5, .or 12 12 6, .shr 4 2 45, .xorM 6 9 .fst 9, .shl 1 3 5, .or 15 15 1, .shl 9 2 19,
    .xorM 10 10 .fst 11, .andn 2 12 14, .or 9 4 9, .andn 5 15 12, .xorM 0 0 .fst 10, .xorM 13 13 .fst 13,
    .xorM 1 7 .fst 12, .xorM 4 6 .fst 14, .xor 8 2 15, .andn 15 11 15, .xor 6 15 9, .xor 7 5 11, .andn 15 9 11,
    .andn 11 14 9, .xor 9 11 12, .xor 5 15 14, .xor 3 13 8, .xor 2 1 7, .xor 1 10 6, .xor 0 0 5, .xor 4 4 9]

/-- The last planes back to the states at `rdi`. -/
def finish : List Op := (List.range 5).map fun x => .st .fst (20 + x) (5 + x)

/-- An iteration: two rounds, and the next round constants. -/
def body : List Instr := rounds.map Op.instr ++ tabNext

/-- The 24 rounds on the four states at `rdi`. -/
def permute4M : Prog isa :=
  .seq (.block (start.map Op.instr ++ (tabInit ++ masks.map Op.instr))) (.seq (.loop (.block body) .ne) (.block (finish.map Op.instr)))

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
