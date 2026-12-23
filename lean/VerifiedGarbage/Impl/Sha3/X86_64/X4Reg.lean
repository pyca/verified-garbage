module

public import VerifiedGarbage.Impl.Sha3.X86_64

/-!
# Keccak-f[1600] on four or eight states at once, in registers: x86-64 with AVX-512

The four interleaved states of `X4.lean` (lane `j` of state `k` the `u64`
at byte `32 j + 8 k` of the 800 bytes at `rdi`), held in thirty-one of the
`ymm` registers of AVX-512 (`VReg`) for the 24 rounds: each lane in a
register of its own (`lreg`, between iterations), and six temporaries,
`ymm10`–`ymm15`, with the EVEX-encoded instructions of `TCB/X86_64/Evex.lean`,
each on 256 bits (four 64-bit elements, one per state). A register is copied
with `vmovdqa64` (`Op.cp`), which a processor does as it renames registers,
without executing anything. `permute4R` loads the 25 lanes, runs the rounds,
two per iteration of its loop, and stores them back; it reads the table of
round constants at `rdx` (each in the four elements of a `u256`, as
`X4.rcTable` stores it) up to `rcx`, and so has the interface of
`X4.permute4` (it does not use the second buffer at `rsi`).

`permute8R` is the same code on eight states, with the `zmm` registers (each
definition below with `w`): the first four are in the low halves, from the
800 bytes at `rdi`, and the others in the high halves, from those at `rsi`.

A round:

* θ: `C[x]` (a copy of one lane of the column, then `vpternlogq` with
  `0x96`, the XOR of its three operands, twice), then, for each `x`,
  `ROTL¹(C[x + 1])` into `ymm15` (`vprorq` by 63) and each lane `(x, y)`
  XORed with it and `C[x - 1]` (`vpternlogq`, `0x96`);
* ρ: each lane but `(0, 0)` rotated in place (`vprorq`). π moves nothing: χ
  reads each lane where it is;
* χ: the five lanes of a plane are written to the five registers it reads,
  each a `vpternlogq` of `B[x] ⊕ (¬B[x+1] ∧ B[x+2])` over whichever of its
  three inputs that register holds (`Op.chi0`, `chi1`, `chi2`), after a copy
  where it holds none of them or a lane still to be read. Which lane goes to
  which of the five registers is chosen in the first of two rounds so that
  the second leaves every lane in the register it started in: lane `(x, y)`
  to that of lane `(z + 3 y, z)`, where `z = 2 (x - y)`, all modulo 5;
* ι: the round constant, loaded into `ymm15`, XORed into lane 0.

`rounds2` is two such rounds in one list, in the order of a list scheduler
that issues, in each cycle, up to three instructions whose inputs are ready,
of which up to two are rotations, those with the longest chain of dependent
instructions first; of the orders its random choices among equals gave, it is
the fastest measured. The second round begins in it before the first ends.

It writes only `rdx`, the flags and the vector registers. Every address is
a pointer plus a constant, and the only branch is the round loop's, so only
the pointers can affect timing.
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

/-- The round constant at `rdx + off`, in each element of `T`. -/
def rcLoad (off : Nat) : Instr := bif w then .vbroadcasti32x4 .xmm15 (at_ .rdx off) else .evLoad T (at_ .rdx off)

end

/-- The instructions of a round, on the registers of the given numbers. -/
inductive Op
  /-- `d := a`. -/
  | cp (d a : Nat)
  /-- `d := d ⊕ a ⊕ b`. -/
  | xor3 (d a b : Nat)
  /-- `d := d ⊕ (¬a ∧ b)`. -/
  | chi0 (d a b : Nat)
  /-- `d := a ⊕ (¬b ∧ d)`. -/
  | chi1 (d a b : Nat)
  /-- `d := a ⊕ (¬d ∧ b)`. -/
  | chi2 (d a b : Nat)
  /-- `d := ROTR^n(a)`. -/
  | ror (d a n : Nat)
  /-- `T` := the round constant at `rdx + off`. -/
  | rc (off : Nat)
  /-- `d := d ⊕ T`. -/
  | xorT (d : Nat)

def Op.instr (w : Bool) : Op → Instr
  | .cp d a => copy w (vreg d) (vreg a)
  | .xor3 d a b => tern w (vreg d) (vreg a) (vreg b) 0x96
  | .chi0 d a b => tern w (vreg d) (vreg a) (vreg b) 0xD2
  | .chi1 d a b => tern w (vreg d) (vreg a) (vreg b) 0x9C
  | .chi2 d a b => tern w (vreg d) (vreg a) (vreg b) 0xC6
  | .ror d a n => X4R.ror w (vreg d) (vreg a) n
  | .rc off => rcLoad w off
  | .xorT d => eb w .vpxorq (vreg d) (vreg d) T

/-- Two rounds. -/
def rounds2 : List Op :=
  [.cp 11 1, .cp 12 16, .cp 14 18, .cp 13 17, .cp 10 0, .xor3 11 20 22, .xor3 14 21 4, .xor3 12 2 23,
    .xor3 11 6 29, .xor3 14 27 9, .xor3 12 7 30, .ror 15 11 63, .xor3 10 19 5, .xor3 13 3 24, .xor3 13 26 8,
    .xor3 10 25 28, .xor3 25 14 15, .xor3 28 14 15, .xor3 0 14 15, .xor3 5 14 15, .xor3 19 14 15,
    .ror 15 12 63, .ror 28 28 46, .xor3 22 10 15, .xor3 6 10 15, .xor3 20 10 15, .xor3 29 10 15, .xor3 1 10 15,
    .ror 15 13 63, .xor3 7 11 15, .xor3 16 11 15, .xor3 30 11 15, .xor3 2 11 15, .xor3 23 11 15, .ror 15 14 63,
    .xor3 3 12 15, .xor3 24 12 15, .xor3 8 12 15, .xor3 26 12 15, .xor3 17 12 15, .ror 15 10 63,
    .xor3 21 13 15, .xor3 9 13 15, .ror 17 17 36, .ror 26 26 43, .ror 2 2 58, .xor3 27 13 15, .cp 11 26,
    .ror 27 27 56, .ror 24 24 39, .xor3 4 13 15, .ror 1 1 63, .ror 6 6 19, .xor3 18 13 15, .rc 0,
    .ror 23 23 21, .ror 20 20 20, .cp 10 20, .cp 20 26, .ror 5 5 61, .ror 21 21 44, .ror 9 9 50, .ror 30 30 3,
    .cp 26 9, .ror 4 4 25, .ror 18 18 37, .chi0 20 9 0, .cp 13 20, .ror 3 3 9, .ror 16 16 2, .chi1 9 23 11,
    .cp 12 9, .ror 22 22 54, .ror 19 19 28, .chi0 26 0 10, .cp 14 26, .chi0 0 10 23, .chi2 23 10 11, .cp 11 17,
    .cp 10 6, .cp 6 17, .cp 17 21, .chi0 6 21 5, .chi1 21 30 11, .ror 25 25 23, .chi0 17 5 10, .chi0 5 10 30,
    .ror 29 29 62, .ror 8 8 8, .ror 7 7 49, .chi2 30 10 11, .cp 11 24, .cp 10 1, .cp 1 24, .cp 24 27,
    .chi0 1 27 28, .chi1 27 2 11, .chi0 24 28 10, .chi0 28 10 2, .chi2 2 10 11, .cp 11 22, .cp 10 8, .cp 8 18,
    .chi0 8 19 22, .cp 22 10, .chi0 22 18 19, .chi1 18 7 10, .chi0 19 11 7, .chi2 7 11 10, .cp 10 29, .cp 29 3,
    .cp 11 3, .cp 3 4, .chi0 3 25 10, .chi0 29 4 25, .chi1 4 16 11, .chi0 25 10 16, .chi2 16 10 11, .cp 11 23,
    .xor3 11 17 27, .xor3 11 19 29, .xor3 12 5 1, .xorT 0, .cp 10 0, .xor3 14 21 28, .ror 15 11 63,
    .xor3 10 6 2, .xor3 14 22 16, .xor3 13 30 24, .xor3 12 7 3, .xor3 0 14 15, .xor3 10 8 4, .xor3 4 14 15,
    .xor3 2 14 15, .xor3 8 14 15, .xor3 13 18 25, .xor3 6 14 15, .ror 15 12 63, .ror 2 2 61, .xor3 27 10 15,
    .xor3 29 10 15, .xor3 19 10 15, .xor3 17 10 15, .xor3 23 10 15, .ror 15 13 63, .xor3 1 11 15,
    .xor3 9 11 15, .xor3 5 11 15, .xor3 7 11 15, .xor3 3 11 15, .ror 15 14 63, .xor3 20 12 15, .xor3 24 12 15,
    .xor3 25 12 15, .xor3 30 12 15, .xor3 18 12 15, .ror 15 10 63, .xor3 16 13 15, .ror 18 18 43,
    .xor3 21 13 15, .cp 11 18, .ror 16 16 50, .ror 1 1 21, .xor3 22 13 15, .xor3 28 13 15, .ror 17 17 20,
    .ror 5 5 58, .cp 10 17, .cp 17 18, .cp 18 16, .ror 20 20 36, .ror 3 3 3, .xor3 26 13 15, .ror 24 24 39,
    .ror 22 22 56, .chi0 17 16 0, .ror 19 19 19, .ror 7 7 49, .rc 32, .ror 23 23 63, .ror 28 28 25,
    .chi0 18 0 10, .chi0 0 10 1, .ror 27 27 54, .ror 21 21 44, .ror 9 9 2, .ror 26 26 37, .chi1 16 1 11,
    .ror 25 25 8, .ror 30 30 9, .xorT 0, .ror 8 8 23, .ror 29 29 62, .chi2 1 10 11, .cp 11 20, .cp 10 19,
    .cp 19 20, .cp 20 21, .ror 4 4 46, .ror 6 6 28, .chi0 20 2 10, .chi0 19 21 2, .chi0 2 10 3, .chi1 21 3 11,
    .chi2 3 10 11, .cp 11 24, .cp 10 23, .cp 23 24, .cp 24 22, .chi0 23 22 4, .chi1 22 5 11, .chi0 24 4 10,
    .chi0 4 10 5, .chi2 5 10 11, .cp 11 27, .cp 10 25, .cp 25 26, .chi0 25 6 27, .cp 27 10, .chi0 27 26 6,
    .chi0 6 11 7, .chi1 26 7 10, .chi2 7 11 10, .cp 11 30, .cp 10 29, .cp 29 30, .cp 30 28, .chi0 30 8 10,
    .chi0 29 28 8, .chi1 28 9 11, .chi0 8 10 9, .chi2 9 10 11]

/-- An iteration: two rounds, and the next round constants (setting ZF after the last). -/
def body (w : Bool) : List Instr :=
  rounds2.map (Op.instr w) ++ [.alu .add .rdx (.imm 64), .alu .cmp .rdx (.reg .rcx)]

/-- The 25 lanes of the four states at `rdi` into their registers. -/
def load : List Instr := (List.range 25).map fun i => .evLoad (lreg i) (at_ .rdi (32 * i))

/-- The 25 lanes back to the four states at `rdi`. -/
def store : List Instr := (List.range 25).map fun i => .evStore (at_ .rdi (32 * i)) (lreg i)

/-- The 25 lanes of the four states at `rsi` into the high halves. -/
def loadH : List Instr := (List.range 25).map fun i => .e5InsertLoad (lreg i) (lreg i) (at_ .rsi (32 * i)) 1

/-- The 25 lanes of the high halves back to the four states at `rsi`. -/
def storeH : List Instr := (List.range 25).map fun i => .e5ExtractStore (at_ .rsi (32 * i)) (lreg i) 1

/-- The 24 rounds on the four states at `rdi`, with the table at `rdx` and
its end in `rcx`. -/
def permute4R : Prog isa := .seq (.block load) (.seq (.loop (.block (body false)) .ne) (.block store))

/-- The 24 rounds on the eight states at `rdi` and `rsi`. -/
def permute8R : Prog isa :=
  .seq (.block (load ++ loadH)) (.seq (.loop (.block (body true)) .ne) (.block (store ++ storeH)))

end VG.Impl.Sha3.X86_64.X4R
