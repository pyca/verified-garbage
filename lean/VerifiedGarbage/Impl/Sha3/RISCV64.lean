module

public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.Impl.Sha3.Tables
public import VerifiedGarbage.Impl.Words64.RISCV64

/-!
# Keccak-f[1600]: RISC-V implementation

`vg_keccak_f1600(state = a0, scratch = a1)`.

The PPC64LE implementation's rounds (`VG.Impl.Sha3.PPC64LE`, after Andy
Polyakov's CRYPTOGAMS `keccak1600-x86_64`: the "lane complementing"
implementation, with the column parities and `D` in registers), for RV64I,
which has no rotation and faults on misaligned accesses:
* A rotation left by `n` is `slli` by `n` into the temporary `t6`, `srli`
  by `64 - n` and `or` (`rol`); a NOT is `xori` with `-1`. The registers
  are PPC64LE's renamed: `r5`–`r9` (row 4) are `a2`–`a6`, `r10`–`r12` and
  `r14`–`r17` are `a7`, `t0`, `t1` and `t2`–`t5`, and `r0` (the
  temporary) is `t6`.
* The state is an argument buffer, whose alignment the contract does not
  state, so the rounds run on a copy in a frame on the stack (`alloc`,
  16-byte aligned), which the prologue loads and the epilogue stores back:
  a doubleword at a time (`ld`, `sd`) if `state` is 8-byte aligned, as a
  Rust `[u64; 25]` is, and a byte at a time (`loadLE64`, `storeLE64`)
  otherwise, a branch on the pointer's low bits. The rounds alternate between the copy (`a0`) and a second
  state in the frame (`a1`): the first round of each iteration reads `a0`
  and writes `a1`, the second the other way round, so after the 24 rounds
  the result is back in the copy. `scratch` is not used.
* **Lane complementing.** While the rounds run, the lanes `1, 2, 8, 12, 17,
  20` (`complLanes`) of the state are kept complemented: that turns most of
  χ's `¬a ∧ b` into an `∧` or an `∨` of the lanes as they are, so that χ
  needs one NOT per plane instead of five. The copies in and out
  complement those lanes.

The frame (`frameBytes`, 608 bytes) is laid out as:

* `[0, 192)`: the 24 round constants, stored by the prologue: each is its
  low bits (an `li`), with its bits 15, 31 and 63 `or`ed in from registers
  that hold them (`rcBuild`), as `Spec.Sha3.RC` builds it;
* `[192, 392)`: the copy of the state;
* `[392, 592)`: the second state;
* `[592, 608)`: the saved `s11` and `s1`.

`s1` holds `state`. The round constant of round `2i + k` is at `8k(s0)`,
where `s11` is the frame plus `16i`; the loop ends when `s11` reaches the
copy of the state (`a0`), after 12 iterations. Every address is a pointer
plus a constant, and the only branches are the round loop's and those on
`state`'s alignment, so only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.Sha3.RISCV64

open VG.RISCV64
open VG.Impl.Words64.RISCV64
open VG.Impl.Sha3 (complLanes)

/-- The temporary that lanes are loaded into, and that rotations use. -/
def T : Reg := .t6

/-! ## Instructions of a round, as on PPC64LE -/

/-- `r = A[i]` (lane `i` of the state at `b`). -/
def ld (r b : Reg) (i : Nat) : List Instr := [.load .d r b (8 * i)]
/-- `r ^= A[i]`. -/
def xl (r b : Reg) (i : Nat) : List Instr := [.load .d T b (8 * i), .logic .xor r r T]
/-- Lane `i` of the state at `b` is set to `r`. -/
def st (b : Reg) (i : Nat) (r : Reg) : List Instr := [.store .d r b (8 * i)]
def xr (r q : Reg) : List Instr := [.logic .xor r r q]
def an (r q : Reg) : List Instr := [.logic .and r r q]
def orr (r q : Reg) : List Instr := [.logic .or r r q]
/-- A rotation left by `0 < n < 64`, through `T`. -/
def rol (r : Reg) (n : Nat) : List Instr :=
  [.shift .sll .d T r n, .shift .srl .d r r (64 - n), .logic .or r r T]
/-- A rotation left by `0 < n < 64` of `r` into `d`, through `T`, leaving `r` as it was. -/
def rolTo (d r : Reg) (n : Nat) : List Instr :=
  [.shift .sll .d T r n, .shift .srl .d d r (64 - n), .logic .or d d T]
/-- `r = ¬r`. -/
def nt (r : Reg) : List Instr := [.logicImm .xor r r (-1)]
/-- `d = ¬q`. -/
def ntTo (d q : Reg) : List Instr := [.logicImm .xor d q (-1)]
/-- `d = a ∧ b`. -/
def anTo (d a b : Reg) : List Instr := [.logic .and d a b]
/-- `d = a ∨ b`. -/
def orrTo (d a b : Reg) : List Instr := [.logic .or d a b]

/-- A round from the state at `s`, up to ι: θ, the `B[x]` of plane 0 and
the first lane of its χ, in `t0`. -/
def roundA (s : Reg) : List Instr := List.flatten [
    -- C[x] = A[x, 4] ⊕ … ⊕ A[x, 0] in a2–a6, loading A[0, 0], A[1, 1], A[2, 2], A[3, 3],
    -- A[4, 4] (the sources of plane 0) into a7, t5, t1, t2, t3 on the way
    ld .a7 s 0, ld .t5 s 6, ld .t1 s 12, ld .t2 s 18,
    xl .a4 s 2, xl .a5 s 3, xr .a2 .a7, xl .a3 s 1,
    xl .a4 s 7, xl .a2 s 5, ld .t3 s 24, xl .a6 s 4,
    xr .a4 .t1, xl .a2 s 10, xl .a5 s 8, xr .a3 .t5,
    xl .a6 s 9, xl .a4 s 17, xl .a2 s 15, xl .a5 s 13,
    xl .a3 s 11, xl .a6 s 14,
    -- D[x] = ROTL¹(C[x + 1]) ⊕ C[x - 1]: D[1] in t4, D[4] in a2, D[2] in a5, D[0] in a3,
    -- D[3] in a6
    rolTo .t4 .a4 1, xr .t4 .a2,
    xr .a5 .t2, rol .a2 1, xr .a2 .a5, xl .a3 s 16,
    rol .a5 1, xr .a5 .a3, xl .a6 s 19, rol .a3 1,
    xr .a3 .a6, rol .a6 1, xr .a6 .a4, xr .t5 .t4,
    xr .t1 .a5, rol .t5 44, xr .t2 .a6, xr .t3 .a2,
    rol .t1 43, xr .a7 .a3, rol .t2 21, orrTo .t0 .t5 .t1,
    rol .t3 14, xr .t0 .a7]

/-- The rest of the round from the state at `s` to the state at `d`, after ι.
Each plane's `B[x]` are in five registers (a7, t0–t3 after plane 0), and χ
computes each lane of the output into a free register (a4, t5, t6), which
it stores: plane 4's into a2–a6, row 4 of the output, which the next round
starts from. -/
def roundB (s d : Reg) : List Instr := List.flatten [
    anTo .a4 .t2 .t3, st d 0 .t0, xr .a4 .t1, ntTo .t6 .t1,
    st d 2 .a4, orr .t6 .t2, anTo .t0 .a7 .t5, xr .t6 .t5,
    xr .t0 .t3, st d 1 .t6, orrTo .a4 .t3 .a7, st d 4 .t0,
    xr .a4 .t2, ld .t3 s 22, st d 3 .a4, ld .a7 s 3,
    ld .t0 s 9, ld .t1 s 10, ld .t2 s 16, xr .a7 .a6,
    xr .t3 .a5, rol .a7 28, xr .t2 .t4, xr .t0 .a2,
    rol .t3 61, rol .t2 45, xr .t1 .a3, rol .t0 20,
    orrTo .a4 .a7 .t3, rol .t1 3, xr .a4 .t2, anTo .t5 .a7 .t0,
    st d 8 .a4, xr .t5 .t3, ntTo .t6 .t3, st d 9 .t5,
    orr .t6 .t2, anTo .a4 .t1 .t2, xr .t6 .t1, xr .a4 .t0,
    st d 7 .t6, orrTo .t5 .t0 .t1, st d 6 .a4, xr .t5 .a7,
    ld .a7 s 1, st d 5 .t5, ld .t0 s 7, ld .t1 s 13,
    ld .t2 s 19, ld .t3 s 20, xr .t1 .a6, xr .t2 .a2,
    rol .t1 25, xr .t0 .a5, rol .t2 8, xr .t3 .a3,
    rol .t0 6, xr .a7 .t4, rol .t3 18, anTo .a4 .t1 .t2,
    rol .a7 1, xr .a4 .t0, nt .t2, st d 11 .a4,
    anTo .t5 .t2 .t3, orrTo .a4 .t0 .t1, xr .t5 .t1, xr .a4 .a7,
    st d 12 .t5, anTo .t5 .a7 .t0, st d 10 .a4, xr .t5 .t3,
    orrTo .a4 .t3 .a7, st d 14 .t5, xr .a4 .t2, ld .a7 s 4,
    st d 13 .a4, ld .t0 s 5, ld .t1 s 11, ld .t2 s 17,
    ld .t3 s 23, xr .t1 .t4, xr .t2 .a5, rol .t1 10,
    xr .t0 .a3, rol .t2 15, xr .t3 .a6, rol .t0 36,
    xr .a7 .a2, rol .t3 56, orrTo .a4 .t1 .t2, rol .a7 27,
    xr .a4 .t0, anTo .t5 .t0 .t1, st d 16 .a4, xr .t5 .a7,
    orrTo .a4 .a7 .t0, nt .t2, st d 15 .t5, xr .a4 .t3,
    orrTo .t5 .t2 .t3, st d 19 .a4, xr .t5 .t1, anTo .a4 .t3 .a7,
    st d 17 .t5, xr .a4 .t2, st d 18 .a4, ld .a7 s 2,
    ld .t0 s 8, ld .t1 s 14, ld .t2 s 15, ld .t3 s 21,
    xr .a7 .a5, xr .t0 .a6, rol .a7 62, xr .t1 .a2,
    rol .t0 55, xr .t2 .a3, rol .t1 39, xr .t3 .t4,
    rol .t2 41, rol .t3 2, anTo .a6 .a7 .t0, nt .t0,
    anTo .a2 .t0 .t1, xr .a6 .t3, orrTo .a3 .t1 .t2, xr .a2 .a7,
    st d 24 .a6, anTo .a4 .t2 .t3, xr .a3 .t0, st d 20 .a2,
    orrTo .a5 .t3 .a7, xr .a4 .t1, st d 21 .a3, xr .a5 .t2,
    st d 22 .a4, st d 23 .a5]

/-- ι in the `k`-th round of an iteration: the round constant, XORed into
lane 0 of the output. -/
def iota (k : Nat) : List Instr := [.load .d T .s11 (8 * k), .logic .xor .t0 .t0 T]

/-- A round from the state at `s` to the state at `d`. -/
def round (s d : Reg) (k : Nat) : List Instr := roundA s ++ iota k ++ roundB s d

/-- Two rounds, from the copy of the state to the second state and back,
then the next pair of round constants. -/
def body : List Instr :=
  round .a0 .a1 0 ++ round .a1 .a0 1 ++ ([.addi .s11 .s11 16] : List Instr)

/-! ## The prologue and the epilogue -/

/-- The bytes of the frame. -/
def frameBytes : Nat := 608

/-- Where in the frame the copy of the state is. -/
def stOff : Nat := 192

/-- Where in the frame the second state is. -/
def scrOff : Nat := 392

/-- The register a lane is copied in through: lanes 20–24 (row 4) through
the registers the rounds expect them in, `a2`–`a6`. -/
def laneReg (i : Nat) : Reg :=
  if i < 20 then .t0 else [Reg.a2, .a3, .a4, .a5, .a6].getD (i - 20) .a2

/-- A NOT if lane `i` is kept complemented. -/
def cmplLane (r : Reg) (i : Nat) : List Instr := if complLanes.contains i then nt r else []

/-- Save `s11` and `s1`, with the frame in `t6`, and keep `state` in `s1`. -/
def save : List Instr :=
  [.addSp .t6 0, .store .d .s11 .t6 592, .store .d .s1 .t6 600, .addi .s1 .a0 0]

/-- Bit `2ʲ - 1` of the round constant of round `k` (`Spec.Sha3.RC`). -/
def rcBit (k j : Nat) : Bool := Spec.Sha3.rc (j + 7 * k)

/-- The bits `0`, `1`, `3` and `7` of the round constant of round `k`: below
2048, an `li`. -/
def rcLo (k : Nat) : Nat :=
  (if rcBit k 0 then 1 else 0) + (if rcBit k 1 then 2 else 0) + (if rcBit k 2 then 8 else 0) +
    (if rcBit k 3 then 128 else 0)

/-- An `or` of `r` into `t0` if `b`. -/
def orIf (b : Bool) (r : Reg) : List Instr := if b then [.logic .or .t0 .t0 r] else []

/-- The round constant of round `k` in `t0`: its low bits, then its bits `15`,
`31` and `63` from `t3`, `t4` and `t5`. -/
def rcBuild (k : Nat) : List Instr :=
  .li .t0 (rcLo k) :: (orIf (rcBit k 4) .t3 ++ orIf (rcBit k 5) .t4 ++ orIf (rcBit k 6) .t5)

/-- `t3 = 2¹⁵`, `t4 = 2³¹`, `t5 = 2⁶³`. -/
def rcHigh : List Instr := [.lui .t3 8, .li .t4 1, .shift .sll .d .t4 .t4 31, .shift .sll .d .t5 .t4 32]

/-- The round constants. -/
def rcStores : List Instr :=
  rcHigh ++ (List.range 24).flatMap fun k => rcBuild k ++ ([.store .d .t0 .t6 (8 * k)] : List Instr)

/-- Lane `i` of the state into the copy, complemented if in `complLanes`. -/
def copyIn (i : Nat) : List Instr :=
  loadLE64 (laneReg i) .t1 .t2 .s1 (8 * i) ++ cmplLane (laneReg i) i ++
    ([.store .d (laneReg i) .t6 (stOff + 8 * i)] : List Instr)

/-- The pointers of the rounds: the copy, the second state, and the round
constants. -/
def pointers : List Instr := [.addSp .a0 stOff, .addSp .a1 scrOff, .addi .s11 .t6 0]

/-- Lane `i` of an 8-byte aligned state into the copy, complemented if in
`complLanes`: a doubleword load. -/
def copyInA (i : Nat) : List Instr :=
  ld (laneReg i) .s1 i ++ cmplLane (laneReg i) i ++
    ([.store .d (laneReg i) .t6 (stOff + 8 * i)] : List Instr)

/-- The registers saved, the round constants stored, and in `t0` the low bits
of `state`: zero exactly when it is 8-byte aligned. -/
def setup : List Instr := save ++ rcStores ++ ([.logicImm .and .t0 .s1 7] : List Instr)

/-- The copy of the state into the frame, a doubleword at a time if `state` is
8-byte aligned and a byte at a time otherwise, then the rounds' pointers. -/
def copyIns : Prog isa :=
  .ite (.zero .t0) (.block ((List.range 25).flatMap copyInA ++ pointers))
    (.block ((List.range 25).flatMap copyIn ++ pointers))

/-- Lane `i` of the copy back into the state, complemented back. -/
def copyOut (i : Nat) : List Instr :=
  ld .t0 .a0 i ++ cmplLane .t0 i ++ storeLE64 .t0 .t1 .t2 .s1 (8 * i)

/-- Restore `s11` and `s1`, from the frame at `a0 - stOff`. -/
def restore : List Instr := [.load .d .s11 .a0 (592 - stOff), .load .d .s1 .a0 (600 - stOff)]

/-- Lane `i` of the copy back into an 8-byte aligned state, complemented
back: a doubleword store. -/
def copyOutA (i : Nat) : List Instr := ld .t0 .a0 i ++ cmplLane .t0 i ++ st .s1 i .t0

/-- The copy back, as `copyIns` chooses, and the registers restored. -/
def epilogue : Prog isa :=
  .seq (.block [.logicImm .and .t0 .s1 7])
    (.ite (.zero .t0) (.block ((List.range 25).flatMap copyOutA ++ restore))
      (.block ((List.range 25).flatMap copyOut ++ restore)))

def main : Prog isa :=
  .seq (.block setup) (.seq copyIns (.seq (.loop (.block body) (.ne .s11 .a0)) epilogue))

def permute : Prog isa := .frame (.alloc frameBytes) main (.free frameBytes)

end VG.Impl.Sha3.RISCV64
