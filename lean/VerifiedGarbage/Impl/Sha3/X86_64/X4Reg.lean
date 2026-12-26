module

public import VerifiedGarbage.Impl.Sha3.X86_64

/-!
# Keccak-f[1600] on four or eight states at once, in registers: x86-64 with AVX-512

The four interleaved states of `X4.lean` (lane `j` of state `k` the `u64`
at byte `32 j + 8 k` of the 800 bytes at `rdi`), held in the thirty-two
`ymm` registers of AVX-512 (`VReg`) for the 24 rounds: each lane in a
register of its own (`lreg`, between iterations), and seven temporaries,
`ymm10`–`ymm15` and `ymm31`, with the EVEX-encoded instructions of `TCB/X86_64/Evex.lean`,
each on 256 bits (four 64-bit elements, one per state). A register is copied
with `vmovdqa64` (`Op.cp`), which a processor does as it renames registers,
without executing anything. `permute4R` loads the 25 lanes, runs the rounds,
two per iteration of its loop, and stores them back. The round constants
are a `static`'s (`rcTab`, each eight times, so that a row fills a `zmm`
register), whose address it puts in `rdx`; `rax` is the offset of the next
row from the table's end. It has the interface of `X4.permute4` (it does not
use the second buffer at `rsi`).

`permute8R` is the same code on eight states, with the `zmm` registers (each
definition below with `w`): the first four are in the low halves, from the
800 bytes at `rdi`, and the others in the high halves, from those at `rsi`.

A round:

* θ: `C[x]` (a copy of one lane of the column, then `vpternlogq` with
  `0x96`, the XOR of its three operands, twice), then, for each `x`,
  `ROTL¹(C[x + 1])` into a temporary (`vprorq` by 63) and each lane `(x, y)`
  XORed with it and `C[x - 1]` (`vpternlogq`, `0x96`);
* ρ: each lane but `(0, 0)` rotated in place (`vprorq`). π moves nothing: χ
  reads each lane where it is;
* χ: `B[x] ⊕ (¬B[x+1] ∧ B[x+2])` in the register of `B[x]`, a `vpternlogq`
  (`Op.chi0`), after copies of the two lanes of a plane that are read again
  once they are overwritten. The five lanes of a plane so stay in the five
  registers they were in, in an order that brings every lane back to the
  register it started in after two rounds;
* ι: the round constant, loaded into `ymm15`, XORed into lane 0.

`rounds2 w` is two such rounds in one list, the second beginning before the
first ends. The assignment of registers and the orders come from the
crypto-notes repository's note 000003 (its rounds for Intel's cores), whose
byte shuffles are rotations here and whose embedded broadcasts are loads;
`rounds8` was then reordered by a search that timed each order on Sapphire
Rapids, and so was `rounds4`.

It writes only `rax`, `rdx`, the flags and the vector registers. Every
address is a pointer plus a constant or, in the table, the round's, and the
only branch is the round loop's, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.X4R

open VG.X86_64
open VG.Impl.Sha3.X86_64 (at_)

/-- `ymm i`, for `i < 32`. -/
def vreg (i : Nat) : VReg :=
  match i with
  | 0 => .lo .xmm0 | 1 => .lo .xmm1 | 2 => .lo .xmm2 | 3 => .lo .xmm3 | 4 => .lo .xmm4 | 5 => .lo .xmm5
  | 6 => .lo .xmm6 | 7 => .lo .xmm7 | 8 => .lo .xmm8 | 9 => .lo .xmm9 | 10 => .lo .xmm10
  | 11 => .lo .xmm11 | 12 => .lo .xmm12 | 13 => .lo .xmm13 | 14 => .lo .xmm14 | 15 => .lo .xmm15
  | 16 => .hi .xmm16 | 17 => .hi .xmm17 | 18 => .hi .xmm18 | 19 => .hi .xmm19 | 20 => .hi .xmm20
  | 21 => .hi .xmm21 | 22 => .hi .xmm22 | 23 => .hi .xmm23 | 24 => .hi .xmm24 | 25 => .hi .xmm25
  | 26 => .hi .xmm26 | 27 => .hi .xmm27 | 28 => .hi .xmm28 | 29 => .hi .xmm29 | 30 => .hi .xmm30
  | _ => .hi .xmm31

/-- The number of the register of lane `i`. -/
def lnum (i : Nat) : Nat :=
  [0, 1, 16, 17, 18, 19, 20, 2, 3, 21, 5, 22, 23, 24, 4, 25, 6, 7, 26, 27, 28, 29, 30, 8, 9].getD i 0

/-- The register of lane `i`. -/
def lreg (i : Nat) : VReg := vreg (lnum i)

/-- The temporary that the round constants are loaded into. -/
def T : VReg := vreg 15

/-- The name of the table of round constants. -/
def rcName : String := "VG_KECCAK_RC_X8"

/-- The round constants, each in the eight elements of a row of 64 bytes. -/
def rcTab : List (BitVec 64) := (List.range 24).flatMap fun r => List.replicate 8 (Spec.Sha3.RC r)

/-- Row `r` of the table, from the one that is `rax` bytes before its end. -/
def rcAt (r : Nat) : MemOp := { base := .rdx, index := some .rax, disp := ((1536 + 64 * r : Nat) : Int) }

/-- `rdx` to the table, and `rax` to its first row. -/
def rcInit : List Instr := [.leaSym .rdx rcName, .mov .rax (.imm (-1536))]

/-- To the row after the next (setting ZF after the last). -/
def rcNext : List Instr := [.alu .add .rax (.imm 128)]

section
variable (w : Bool)

/-- `op d, a, b`. -/
def eb (op : EBinOp) (d a b : VReg) : Instr := bif w then .e5op (.bin op d a b) else .eop (.bin op d a b)

/-- `vpternlogq d, a, b, imm`. -/
def tern (d a b : VReg) (imm : BitVec 8) : Instr :=
  bif w then .e5op (.vpternlogq d a b imm) else .eop (.vpternlogq d a b imm)

/-- `vprorq d, a, n`. -/
def ror (d a : VReg) (n : Nat) : Instr :=
  bif w then .e5op (.vprorq d a (BitVec.ofNat 8 n)) else .eop (.vprorq d a (BitVec.ofNat 8 n))

/-- `d := a`: `vmovdqa64 d, a`. -/
def copy (d a : VReg) : Instr := bif w then .e5op (.vmovdqa64 d a) else .eop (.vmovdqa64 d a)

/-- The round constant of row `r`, in each element of `T`. -/
def rcLoad (r : Nat) : Instr :=
  bif w then .vmovdqu32Tbl .xmm15 (rcAt r) rcName rcTab else .vmovdquTbl .xmm15 (rcAt r) rcName rcTab

end

/-- The instructions of a round, on the registers of the given numbers. -/
inductive Op
  /-- `d := a`. -/
  | cp (d a : Nat)
  /-- `d := d ⊕ a ⊕ b`. -/
  | xor3 (d a b : Nat)
  /-- `d := d ⊕ (¬a ∧ b)`. -/
  | chi0 (d a b : Nat)
  /-- `d := ROTR^n(a)`. -/
  | ror (d a n : Nat)
  /-- `T` := the round constant of row `r`. -/
  | rc (r : Nat)
  /-- `d := d ⊕ T`. -/
  | xorT (d : Nat)

def Op.instr (w : Bool) : Op → Instr
  | .cp d a => copy w (vreg d) (vreg a)
  | .xor3 d a b => tern w (vreg d) (vreg a) (vreg b) 0x96
  | .chi0 d a b => tern w (vreg d) (vreg a) (vreg b) 0xD2
  | .ror d a n => X4R.ror w (vreg d) (vreg a) n
  | .rc r => rcLoad w r
  | .xorT d => eb w .vpxorq (vreg d) (vreg d) T

/-- Two rounds, in the order for eight states. -/
def rounds8 : List Op :=
  [.cp 12 18, .cp 14 17, .cp 13 1, .xor3 13 20 22, .xor3 14 3 24, .cp 11 16, .xor3 11 2 23, .cp 31 0,
    .xor3 14 26 8, .xor3 13 6 29, .xor3 11 7 30, .ror 10 11 63, .xor3 31 19 5, .xor3 31 25 28, .xor3 22 31 10,
    .xor3 20 31 10, .xor3 6 31 10, .xor3 1 31 10, .xor3 29 31 10, .ror 10 31 63, .xor3 12 21 4, .xor3 4 14 10,
    .xor3 12 27 9, .xor3 21 14 10, .xor3 18 14 10, .xor3 9 14 10, .xor3 27 14 10, .ror 31 12 63, .xor3 8 11 31,
    .xor3 3 11 31, .xor3 24 11 31, .ror 10 14 63, .xor3 7 13 10, .xor3 30 13 10, .xor3 16 13 10, .ror 14 13 63,
    .xor3 26 11 31, .xor3 5 12 14, .ror 5 5 61, .xor3 17 11 31, .ror 31 20 20, .ror 20 26 43, .ror 26 9 50,
    .xor3 23 13 10, .rc 0, .xor3 2 13 10, .ror 10 6 19, .ror 6 17 36, .ror 17 21 44, .ror 21 30 3, .ror 9 23 21,
    .cp 23 31, .chi0 23 9 20, .ror 13 1 63, .ror 1 24 39, .cp 30 10, .cp 11 9, .xor3 25 12 14, .ror 24 27 56,
    .xor3 28 12 14, .ror 28 28 46, .xor3 19 12 14, .xor3 0 12 14, .cp 12 21, .ror 14 22 54, .ror 22 8 8,
    .ror 8 18 37, .chi0 9 20 26, .chi0 20 26 0, .chi0 26 0 31, .chi0 0 31 11, .xorT 0, .ror 27 2 58, .ror 18 7 49,
    .chi0 30 21 6, .chi0 21 6 17, .chi0 6 17 5, .chi0 17 5 10, .ror 31 29 62, .ror 29 3 9, .ror 3 4 25, .cp 11 18,
    .cp 2 13, .ror 25 25 23, .ror 19 19 28, .chi0 2 27 1, .cp 7 27, .chi0 27 1 24, .chi0 1 24 28, .ror 4 16 2,
    .cp 16 31, .chi0 24 28 13, .chi0 28 13 7, .chi0 5 10 12, .cp 10 0, .cp 7 14, .chi0 7 18 22, .cp 13 23,
    .chi0 18 22 8, .chi0 22 8 19, .chi0 8 19 14, .cp 12 4, .chi0 16 4 29, .chi0 4 29 3, .chi0 29 3 25,
    .chi0 3 25 31, .chi0 25 31 12, .cp 12 26, .xor3 12 21 28, .chi0 19 14 11, .cp 11 9, .cp 14 20, .xor3 12 22 16,
    .xor3 13 17 27, .xor3 13 19 29, .xor3 10 6 2, .xor3 11 5 1, .xor3 10 8 4, .xor3 11 7 3, .ror 31 11 63,
    .xor3 17 10 31, .xor3 27 10 31, .xor3 29 10 31, .xor3 19 10 31, .xor3 23 10 31, .ror 31 12 63, .xor3 14 30 24,
    .xor3 24 11 31, .xor3 30 11 31, .xor3 14 18 25, .xor3 18 11 31, .rc 1, .xor3 20 11 31, .xor3 25 11 31,
    .ror 11 13 63, .xor3 8 12 11, .xor3 4 12 11, .ror 31 14 63, .xor3 2 12 11, .ror 2 2 61, .xor3 0 12 11,
    .xor3 6 12 11, .ror 12 10 63, .ror 10 19 19, .xor3 26 14 12, .ror 19 20 36, .xor3 21 14 12, .ror 20 21 44,
    .xor3 3 13 31, .ror 21 3 3, .xor3 16 14 12, .ror 11 17 20, .ror 17 18 43, .ror 18 16 50, .ror 4 4 46,
    .xor3 1 13 31, .ror 16 1 21, .cp 1 11, .xor3 28 14 12, .xor3 9 13 31, .xor3 7 13 31, .xor3 5 13 31,
    .ror 13 23 63, .ror 23 24 39, .xor3 22 14 12, .ror 12 29 62, .ror 24 22 56, .ror 22 5 58, .ror 14 27 54,
    .cp 3 10, .chi0 3 21 19, .cp 31 21, .chi0 21 19 20, .chi0 1 16 17, .ror 29 30 9, .ror 27 25 8, .chi0 19 20 2,
    .ror 6 6 28, .chi0 20 2 10, .ror 25 26 37, .ror 26 7 49, .chi0 2 10 31, .cp 31 26, .cp 7 14, .ror 30 28 25,
    .ror 28 9 2, .chi0 7 26 27, .cp 5 16, .chi0 16 17 18, .chi0 17 18 0, .chi0 18 0 11, .ror 8 8 23, .chi0 0 11 5,
    .cp 5 13, .chi0 5 22 23, .cp 10 22, .chi0 22 23 24, .chi0 26 27 25, .chi0 27 25 6, .cp 11 28, .xorT 0,
    .chi0 23 24 4, .chi0 24 4 13, .cp 9 12, .chi0 9 28 29, .chi0 28 29 30, .chi0 29 30 8, .chi0 30 8 12,
    .chi0 25 6 14, .chi0 4 13 10, .chi0 8 12 11, .chi0 6 14 31]

/-- Two rounds, in the order for four states. -/
def rounds4 : List Op :=
  [.cp 14 17, .cp 13 1, .xor3 14 3 24, .cp 12 18, .xor3 12 21 4, .cp 10 0, .xor3 10 19 5, .cp 11 16,
    .xor3 11 2 23, .xor3 11 7 30, .ror 31 11 63, .xor3 13 20 22, .xor3 10 25 28, .xor3 22 10 31, .xor3 13 6 29,
    .xor3 6 10 31, .xor3 12 27 9, .xor3 20 10 31, .xor3 29 10 31, .xor3 1 10 31, .ror 31 12 63, .xor3 3 11 31,
    .xor3 14 26 8, .xor3 8 11 31, .ror 10 10 63, .xor3 18 14 10, .xor3 17 11 31, .xor3 26 11 31, .xor3 24 11 31,
    .ror 11 14 63, .xor3 30 13 11, .xor3 9 14 10, .xor3 16 13 11, .ror 31 13 63, .xor3 28 12 31, .xor3 25 12 31,
    .xor3 0 12 31, .xor3 19 12 31, .xor3 5 12 31, .ror 12 20 20, .xor3 23 13 11, .ror 31 22 54, .ror 20 26 43,
    .ror 26 9 50, .ror 9 23 21, .xor3 21 14 10, .ror 22 6 19, .ror 5 5 61, .xor3 4 14 10, .cp 23 12, .ror 6 17 36,
    .xor3 27 14 10, .ror 14 1 63, .ror 1 24 39, .chi0 23 9 20, .ror 17 21 44, .ror 21 30 3, .xor3 7 13 11,
    .xor3 2 13 11, .ror 24 27 56, .ror 27 2 58, .ror 13 29 62, .rc 0, .cp 2 9, .chi0 9 20 26, .cp 11 21,
    .cp 30 22, .chi0 30 21 6, .chi0 21 6 17, .chi0 6 17 5, .chi0 17 5 22, .chi0 5 22 11, .cp 11 9, .ror 22 8 8,
    .ror 8 18 37, .chi0 20 26 0, .ror 28 28 46, .ror 19 19 28, .ror 18 7 49, .chi0 26 0 12, .cp 7 31, .ror 29 3 9,
    .chi0 0 12 2, .cp 2 14, .cp 10 27, .ror 3 4 25, .chi0 2 27 1, .chi0 27 1 24, .chi0 1 24 28, .xor3 11 5 1,
    .ror 25 25 23, .xorT 0, .ror 4 16 2, .cp 16 13, .chi0 24 28 14, .chi0 28 14 10, .cp 10 18, .cp 14 4,
    .cp 12 26, .xor3 12 21 28, .chi0 7 18 22, .chi0 18 22 8, .chi0 22 8 19, .chi0 8 19 31, .chi0 19 31 10,
    .chi0 16 4 29, .chi0 4 29 3, .chi0 29 3 25, .xor3 12 22 16, .chi0 3 25 13, .cp 10 0, .ror 31 12 63,
    .chi0 25 13 14, .cp 13 23, .xor3 13 17 27, .xor3 11 7 3, .ror 14 11 63, .xor3 10 6 2, .xor3 13 19 29,
    .xor3 10 8 4, .xor3 17 10 14, .xor3 23 10 14, .xor3 19 10 14, .xor3 29 10 14, .xor3 27 10 14, .cp 14 20,
    .xor3 14 30 24, .xor3 30 11 31, .xor3 14 18 25, .ror 10 10 63, .xor3 16 14 10, .xor3 25 11 31, .xor3 18 11 31,
    .xor3 20 11 31, .xor3 24 11 31, .ror 11 14 63, .xor3 3 13 11, .ror 31 29 62, .xor3 22 14 10, .ror 29 13 63,
    .xor3 6 12 29, .xor3 0 12 29, .xor3 28 14 10, .xor3 21 14 10, .xor3 26 14 10, .ror 10 19 19, .ror 19 20 36,
    .ror 20 21 44, .ror 21 3 3, .xor3 4 12 29, .xor3 2 12 29, .ror 2 2 61, .rc 1, .xor3 8 12 29, .ror 12 23 63,
    .ror 29 17 20, .ror 17 18 43, .ror 4 4 46, .xor3 1 13 11, .ror 18 16 50, .ror 16 1 21, .xor3 5 13 11,
    .cp 3 10, .chi0 3 21 19, .ror 23 24 39, .ror 24 22 56, .ror 22 5 58, .cp 5 16, .ror 14 27 54, .cp 1 29,
    .chi0 1 16 17, .chi0 16 17 18, .xor3 9 13 11, .chi0 17 18 0, .xor3 7 13 11, .chi0 18 0 29, .chi0 0 29 5,
    .cp 13 21, .cp 5 12, .ror 6 6 28, .ror 29 30 9, .ror 30 28 25, .ror 28 9 2, .ror 27 25 8, .ror 25 26 37,
    .ror 26 7 49, .xorT 0, .chi0 5 22 23, .cp 11 22, .chi0 22 23 24, .chi0 23 24 4, .chi0 24 4 12, .chi0 4 12 11,
    .chi0 21 19 20, .chi0 19 20 2, .cp 9 31, .cp 12 28, .chi0 20 2 10, .cp 11 26, .cp 7 14, .chi0 7 26 27,
    .chi0 26 27 25, .ror 8 8 23, .chi0 9 28 29, .chi0 28 29 30, .chi0 27 25 6, .chi0 29 30 8, .chi0 30 8 31,
    .chi0 2 10 13, .chi0 25 6 14, .chi0 6 14 11, .chi0 8 31 12]

/-- Two rounds. -/
def rounds2 (w : Bool) : List Op := bif w then rounds8 else rounds4

/-- An iteration: two rounds, and the next round constants. -/
def body (w : Bool) : List Instr := (rounds2 w).map (Op.instr w) ++ rcNext

/-- The 24 rounds, on the states in the registers. -/
def rounds (w : Bool) : Prog isa := .seq (.block rcInit) (.loop (.block (body w)) .ne)

/-- The 25 lanes of the four states at `rdi` into their registers. -/
def load : List Instr := (List.range 25).map fun i => .evLoad (lreg i) (at_ .rdi (32 * i))

/-- The 25 lanes back to the four states at `rdi`. -/
def store : List Instr := (List.range 25).map fun i => .evStore (at_ .rdi (32 * i)) (lreg i)

/-- The 25 lanes of the four states at `rsi` into the high halves. -/
def loadH : List Instr := (List.range 25).map fun i => .e5InsertLoad (lreg i) (lreg i) (at_ .rsi (32 * i)) 1

/-- The 25 lanes of the high halves back to the four states at `rsi`. -/
def storeH : List Instr := (List.range 25).map fun i => .e5ExtractStore (at_ .rsi (32 * i)) (lreg i) 1

/-- The 24 rounds on the four states at `rdi`. -/
def permute4R : Prog isa := .seq (.block load) (.seq (rounds false) (.block store))

/-- The 24 rounds on the eight states at `rdi` and `rsi`. -/
def permute8R : Prog isa :=
  .seq (.block (load ++ loadH)) (.seq (rounds true) (.block (store ++ storeH)))

end VG.Impl.Sha3.X86_64.X4R
