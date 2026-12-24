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
loads the round constants from `X4R.rcTab`. `permute4M` runs two rounds per iteration of its loop, the first from the
buffer at `rdi` to the one at `rsi`, the second back.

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
  /-- `d :=` the round constant of row `r` (`X4R.rcAt`). -/
  | rc (d r : Nat)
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
  | .rc d r => .vmovdquTbl (xreg d) (X4R.rcAt r) X4R.rcName X4R.rcTab
  | .st b i a => X4.st b.reg i (xreg a)

/-- The column parities of the states at `rdi` to `ymm0`–`ymm4`, and their
last planes to `ymm5`–`ymm9`. -/
def start : List Op :=
  (List.range 5).flatMap (fun x =>
    ([.ld x .fst x, .xorM x x .fst (x + 5), .xorM x x .fst (x + 10), .xorM x x .fst (x + 15), .xorM x x .fst (x + 20)] : List Op)) ++
    (List.range 5).map fun x => .ld (5 + x) .fst (20 + x)

/-- Two rounds. -/
def rounds : List Op :=
  [.shr 13 3 63, .shr 10 2 63, .dbl 14 2, .dbl 11 4, .xor 13 13 1, .xor 12 10 0, .shr 10 0 63, .shr 15 1 63,
    .xor 12 12 14, .xor 14 15 4, .dbl 15 1, .xor 15 14 15, .shr 14 4 63, .xor 10 10 3, .dbl 3 3, .xor 13 13 3,
    .xor 14 14 2, .dbl 1 0, .xorM 3 12 .fst 6, .xor 14 14 11, .xor 11 10 1, .xorM 10 13 .fst 12,
    .xorM 1 15 .fst 0, .xor 2 11 9, .xorM 0 14 .fst 18, .shr 9 3 20, .shl 4 3 44, .or 3 9 4, .shl 9 10 43,
    .shr 10 10 21, .or 4 10 9, .shl 10 0 21, .shr 9 0 43, .or 10 9 10, .shr 9 2 50, .shl 2 2 14, .or 2 9 2,
    .xorM 9 14 .fst 3, .andn 0 4 10, .xor 0 0 3, .st .snd 1 0, .andn 0 10 2, .xor 0 0 4, .st .snd 2 0,
    .andn 0 2 1, .xor 10 0 10, .st .snd 3 10, .andn 10 3 4, .xor 7 13 7, .andn 4 1 3, .xorM 0 12 .fst 16,
    .xor 10 10 1, .xor 1 4 2, .xorM 3 15 .fst 10, .shl 4 7 61, .st .snd 4 1, .shr 2 7 3, .shr 1 9 36, .rc 7 0,
    .or 4 2 4, .xor 10 10 7, .shl 2 9 28, .shl 7 0 45, .or 2 1 2, .st .snd 0 10, .shr 10 0 19,
    .xorM 1 11 .fst 9, .shl 9 3 3, .or 10 10 7, .shr 3 3 61, .andn 0 4 2, .or 9 3 9, .xor 0 0 10, .shl 7 1 20,
    .shr 3 1 44, .or 1 3 7, .st .snd 8 0, .xorM 0 12 .fst 1, .xorM 7 11 .fst 19, .andn 3 1 9, .xor 3 3 2,
    .st .snd 5 3, .andn 3 9 10, .xor 3 3 1, .andn 2 2 1, .st .snd 6 3, .andn 10 10 4, .xor 3 2 4, .xor 4 15 5,
    .xorM 2 13 .fst 7, .xor 10 10 9, .st .snd 9 3, .xorM 3 14 .fst 13, .shl 5 4 18, .shr 4 4 46, .st .snd 7 10,
    .or 10 4 5, .shl 9 2 6, .shr 1 2 58, .dbl 4 0, .or 1 1 9, .shr 2 0 63, .shl 5 7 8, .or 4 2 4, .shr 9 7 56,
    .xorM 7 11 .fst 4, .shr 0 3 39, .or 2 9 5, .shl 9 3 25, .xorM 5 15 .fst 5, .or 9 0 9, .xorM 0 13 .fst 17,
    .andn 3 1 9, .xor 3 3 4, .st .snd 10 3, .andn 3 9 2, .xor 3 3 1, .st .snd 11 3, .andn 3 2 10, .xor 3 3 9,
    .st .snd 12 3, .xor 9 14 8, .andn 8 4 1, .andn 3 10 4, .shr 4 7 37, .xor 3 3 2, .xor 10 8 10, .shl 8 7 27,
    .shl 2 9 56, .or 8 4 8, .st .snd 13 3, .shr 3 9 8, .xorM 9 12 .fst 11, .shl 4 0 15, .or 3 3 2,
    .st .snd 14 10, .shr 10 0 49, .shr 0 5 28, .or 10 10 4, .shl 5 5 36, .shr 4 9 54, .andn 2 3 8, .or 5 0 5,
    .shl 1 9 10, .xor 9 2 10, .andn 0 10 3, .or 4 4 1, .andn 7 8 5, .st .snd 18 9, .xorM 1 9 .snd 3,
    .xor 2 7 3, .xor 3 0 4, .andn 10 4 10, .andn 0 5 4, .xor 10 10 5, .xor 5 0 8, .xorM 13 13 .fst 2,
    .xorM 1 1 .snd 8, .st .snd 19 2, .xorM 4 3 .snd 2, .xorM 8 2 .snd 4, .st .snd 16 10, .xorM 10 10 .snd 1,
    .xorM 0 1 .snd 13, .shl 1 13 62, .st .snd 17 3, .xorM 3 4 .snd 7, .xorM 4 8 .snd 9, .st .snd 15 5,
    .shr 13 13 2, .xorM 8 15 .fst 15, .xorM 14 14 .fst 8, .or 15 13 1, .xorM 13 5 .snd 0, .xor 12 12 6,
    .xorM 11 11 .fst 14, .shr 9 8 23, .shl 2 12 2, .xorM 10 10 .snd 6, .xorM 5 3 .snd 12, .shr 12 12 62,
    .shl 7 8 41, .xorM 13 13 .snd 5, .xorM 8 4 .snd 14, .or 12 12 2, .shl 3 11 39, .or 4 9 7, .shr 6 14 9,
    .xorM 13 13 .snd 10, .shl 14 14 55, .shr 11 11 25, .xorM 10 10 .snd 11, .or 14 6 14, .or 2 11 3,
    .andn 11 12 15, .andn 9 4 12, .xor 3 9 2, .xor 11 11 4, .andn 9 2 4, .andn 7 14 2, .xor 0 0 11,
    .xor 6 9 14, .andn 14 15 14, .xor 15 7 15, .xor 14 14 12, .xor 12 5 3, .shr 9 0 63, .xor 10 10 6,
    .xor 1 13 15, .shr 13 12 63, .xor 5 8 14, .xor 7 9 10, .xor 13 13 1, .dbl 2 0, .dbl 9 5, .dbl 4 12,
    .xor 2 7 2, .xor 13 13 4, .shr 8 5 63, .shr 7 1 63, .xor 12 8 12, .xor 4 7 0, .dbl 8 1, .shr 0 10 63,
    .xor 12 12 9, .xor 9 4 8, .xor 1 0 5, .xorM 0 2 .snd 12, .dbl 10 10, .xorM 5 13 .snd 6, .xorM 4 12 .snd 18,
    .xor 10 1 10, .xor 14 9 14, .shl 8 0 43, .shr 1 0 21, .or 7 1 8, .shl 1 5 44, .shr 8 5 20,
    .xorM 0 10 .snd 0, .or 5 8 1, .xorM 1 9 .snd 9, .shl 8 4 21, .shr 4 4 43, .or 4 4 8, .shl 8 14 14,
    .shr 14 14 50, .or 14 14 8, .andn 8 7 4, .xor 8 8 5, .st .fst 1 8, .andn 8 4 14, .xor 8 8 7, .st .fst 2 8,
    .andn 8 14 0, .xor 4 8 4, .st .fst 3 4, .andn 8 5 7, .xor 4 2 3, .andn 5 0 5, .xorM 7 12 .snd 3,
    .xor 8 8 0, .xor 14 5 14, .xorM 5 13 .snd 16, .xorM 0 10 .snd 10, .st .fst 4 14, .shr 14 7 36, .rc 3 1,
    .xor 3 8 3, .st .fst 0 3, .shl 7 7 28, .shl 3 1 20, .or 14 14 7, .shr 7 1 44, .shl 8 5 45, .or 1 7 3,
    .shr 3 5 19, .shr 7 4 3, .or 3 3 8, .shl 4 4 61, .shl 8 0 3, .or 4 7 4, .shr 0 0 61, .xorM 5 2 .snd 7,
    .or 8 0 8, .xorM 7 9 .snd 19, .andn 0 1 8, .xor 0 0 14, .st .fst 5 0, .andn 0 8 3, .xor 0 0 1,
    .st .fst 6 0, .andn 0 3 4, .xor 8 0 8, .st .fst 7 8, .xor 15 10 15, .andn 8 14 1, .andn 14 4 14,
    .xorM 1 12 .snd 13, .xor 14 14 3, .xor 4 8 4, .shl 3 15 18, .shr 15 15 46, .or 15 15 3, .st .fst 8 14,
    .xorM 14 13 .snd 1, .shl 3 1 25, .shr 1 1 39, .or 0 1 3, .st .fst 9 4, .shl 8 7 8, .shr 4 7 56, .or 7 4 8,
    .shr 3 5 58, .shl 8 5 6, .dbl 4 14, .or 5 3 8, .shr 14 14 63, .andn 1 7 15, .andn 3 0 7, .or 14 14 4,
    .xor 8 1 0, .andn 0 5 0, .xor 1 3 5, .st .fst 12 8, .andn 8 14 5, .xor 0 0 14, .xor 11 12 11,
    .andn 14 15 14, .xor 15 8 15, .xor 14 14 7, .xorM 5 9 .snd 4, .st .fst 11 1, .xorM 7 10 .snd 5,
    .st .fst 13 14, .xorM 14 13 .snd 11, .xorM 8 2 .snd 17, .st .fst 10 0, .shr 0 5 37, .shl 3 5 27, .or 1 0 3,
    .st .fst 14 15, .shl 15 8 15, .shr 3 8 49, .or 15 3 15, .shr 8 14 54, .shl 14 14 10, .or 14 8 14,
    .shl 3 7 36, .shr 7 7 28, .or 7 7 3, .shl 0 11 56, .shr 11 11 8, .andn 5 14 15, .or 11 11 0, .xor 5 5 7,
    .andn 4 7 14, .andn 7 1 7, .xorM 8 2 .snd 2, .xor 7 7 11, .xor 4 4 1, .andn 2 11 1, .st .fst 16 5,
    .xor 2 2 15, .andn 11 15 11, .xorM 15 5 .fst 1, .xorM 0 4 .fst 0, .st .fst 15 4, .xor 14 11 14,
    .xorM 12 12 .snd 8, .xorM 11 7 .fst 4, .st .fst 19 7, .shr 1 8 2, .shl 4 8 62, .xorM 15 15 .fst 6,
    .xorM 5 2 .fst 3, .st .fst 18 2, .or 8 1 4, .xorM 7 14 .fst 2, .xorM 11 11 .fst 9, .st .fst 17 14,
    .xor 14 13 6, .xorM 13 9 .snd 14, .xorM 10 10 .snd 15, .shr 6 12 9, .shr 2 14 62, .xorM 9 7 .fst 7,
    .shl 14 14 2, .shl 12 12 55, .xorM 5 5 .fst 8, .or 12 6 12, .shr 6 10 23, .or 14 2 14, .shl 7 13 39,
    .xorM 0 0 .fst 5, .shl 10 10 41, .shr 13 13 25, .xorM 4 9 .fst 12, .or 10 6 10, .or 13 13 7,
    .xorM 11 11 .fst 14, .xorM 15 15 .fst 11, .andn 9 10 14, .xorM 0 0 .fst 10, .xorM 3 5 .fst 13,
    .andn 2 13 10, .xor 6 2 12, .xor 7 9 13, .andn 13 12 13, .andn 12 8 12, .xor 2 4 7, .xor 9 12 14,
    .andn 14 14 8, .xor 5 13 8, .xor 8 14 10, .xor 1 15 6, .xor 4 11 9, .xor 0 0 5, .xor 3 3 8]

/-- The last planes back to the states at `rdi`. -/
def finish : List Op := (List.range 5).map fun x => .st .fst (20 + x) (5 + x)

/-- An iteration: two rounds, and the next round constants. -/
def body : List Instr := rounds.map Op.instr ++ X4R.rcNext

/-- The 24 rounds on the four states at `rdi`. -/
def permute4M : Prog isa :=
  .seq (.block (start.map Op.instr ++ X4R.rcInit)) (.seq (.loop (.block body) .ne) (.block (finish.map Op.instr)))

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
