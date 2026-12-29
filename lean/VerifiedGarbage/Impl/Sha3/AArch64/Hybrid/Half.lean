module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3

/-!
# Half of Keccak-f[1600] on two states, beside all of it on a third

`vg_keccak_f1600_x2half_x1_sha3(states = x0, state = x1, scratch = x2, half = x3)`,
with FEAT_SHA3: 12 rounds of the two states interleaved at `states` in vector
registers (the first 12 if `half` is 0, else the last), while the one at
`state` goes through all 24 in general registers. Cores with one or two vector
units for FEAT_SHA3 take as long for a vector round as for two general ones, so
two calls permute four states in about the time that `X3.lean` takes for three.

The general rounds leave ρ's rotations pending (`Scalar/Round.lean`), with two
free registers. An iteration of the loop, of 6, is two vector rounds and four
general ones, interleaved (`order`).

`x30` points to a window of the memory of the two states, which are in
registers: 32 bytes for the lanes the general rounds spill, the count of the
iterations left, and, 48 bytes in, the iteration's round constants, two for the
vector rounds and then four for the general ones. It advances by 48 bytes: the
table ends 336 bytes in, and the pointers follow it. The callee-saved registers
the code writes are kept in the memory of the third state, which is in
registers too. So the function needs no stack.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64.Hybrid.Half

open VG.AArch64
open VG.Impl.AArch64Schedule (schedule)
open VG.Impl.Sha3.AArch64.RoundConstants (rcs sym)
open VG.Impl.Sha3.AArch64.Scalar (Conf keptReg loadLane storeLane)

/-- The general rounds: lanes spilled to memory at `x30`. -/
def conf : Conf := { X3.conf with lazy := true }

/-- ι of general round `r` of the loop's body. -/
def genIota (r : Nat) : List Instr := [.ldr .x .x16 .x30 (64 + 8 * r), .logic .eor .x .x0 .x0 .x16]

/-- Two general rounds, the `k`th two of the loop's body. -/
def genTwo (k : Nat) : List Instr := conf.round 0 ++ genIota (2 * k) ++ conf.round 1 ++ genIota (2 * k + 1)

/-- Two vector rounds. -/
def vecBody : List Instr := Sha3.Vector.round 0 2 0 ++ X3.vecIota 0 ++ Sha3.Vector.round 0 2 1 ++ X3.vecIota 1

/-- Two rounds of the pair and four of the third state, in the order written. -/
def plain : List Instr := vecBody ++ (genTwo 0 ++ genTwo 1)

/-- The order the instructions run in (`schedule`), found by timing many on Neoverse cores. -/
def order : List Nat :=
  [140, 152, 6, 142, 139, 153, 7, 0, 137, 0, 140, 137, 143, 2, 136, 144, 141, 137, 137, 4, 143, 136, 0, 138, 133, 137,
    135, 136, 134, 133, 134, 133, 138, 133, 133, 1, 142, 0, 131, 131, 149, 1, 0, 130, 140, 131, 0, 139, 141, 6, 133,
    131, 0, 14, 125, 137, 131, 128, 125, 132, 128, 125, 131, 125, 129, 125, 128, 128, 128, 128, 129, 128, 0, 0, 2,
    125, 124, 127, 127, 126, 125, 124, 5, 123, 123, 123, 123, 123, 122, 121, 122, 122, 10, 120, 122, 120, 121, 120, 4,
    119, 119, 119, 3, 118, 1, 117, 123, 117, 0, 116, 6, 115, 155, 1, 5, 114, 113, 114, 113, 113, 113, 113, 150, 113,
    114, 114, 1, 112, 113, 6, 6, 110, 110, 2, 109, 110, 110, 140, 109, 109, 3, 108, 5, 107, 107, 108, 107, 108, 4,
    106, 2, 105, 3, 104, 111, 107, 104, 104, 116, 108, 111, 3, 104, 104, 104, 103, 109, 2, 102, 107, 2, 1, 102, 2, 1,
    100, 98, 1, 99, 99, 97, 97, 97, 97, 1, 96, 96, 109, 1, 100, 101, 0, 95, 0, 98, 108, 93, 94, 94, 96, 100, 93, 99,
    0, 98, 0, 97, 91, 93, 93, 93, 0, 94, 94, 90, 91, 90, 1, 0, 88, 88, 88, 88, 88, 89, 93, 0, 1, 86, 86, 87, 107, 86,
    87, 86, 86, 86, 86, 0, 85, 85, 90, 85, 88, 85, 0, 85, 0, 0, 83, 82, 0, 81, 81, 0, 87, 80, 80, 80, 81, 1, 0, 78,
    79, 1, 77, 0, 76, 0, 0, 74, 74, 74, 74, 112, 74, 75, 6, 74, 73, 74, 74, 76, 76, 74, 73, 73, 73, 0, 72, 0, 71, 7,
    70, 70, 70, 70, 70, 70, 70, 70, 81, 81, 0, 75, 69, 81, 84, 0, 69, 68, 71, 3, 76, 70, 72, 74, 70, 5, 70, 66, 70, 3,
    69, 2, 2, 2, 0, 1, 63, 62, 60, 61, 64, 60, 70, 60, 77, 0, 67, 76, 66, 64, 59, 70, 59, 70, 0, 69, 58, 61, 63, 0,
    10, 12, 60, 55, 56, 14, 60, 56, 0, 53, 55, 55, 11, 52, 52, 64, 52, 52, 52, 52, 6, 51, 51, 52, 55, 55, 51, 53, 51,
    62, 51, 51, 51, 51, 51, 0, 7, 7, 48, 48, 51, 2, 3, 48, 46, 47, 46, 46, 51, 46, 46, 46, 51, 46, 47, 47, 46, 4, 46,
    45, 45, 45, 45, 79, 45, 0, 44, 45, 44, 4, 43, 44, 43, 43, 4, 44, 3, 42, 41, 41, 41, 3, 40, 40, 4, 39, 3, 39, 38,
    3, 38, 37, 4, 36, 3, 35, 42, 35, 35, 1, 35, 51, 35, 37, 40, 2, 36, 1, 37, 35, 35, 2, 1, 31, 34, 34, 34, 34, 30,
    33, 31, 2, 1, 30, 29, 29, 2, 33, 27, 27, 27, 31, 27, 45, 41, 1, 1, 25, 30, 31, 35, 36, 26, 1, 1, 23, 2, 31, 33,
    22, 22, 22, 25, 26, 26, 22, 25, 25, 25, 1, 23, 23, 22, 22, 2, 20, 0, 0, 18, 24, 18, 0, 22, 0, 16, 16, 16, 16, 16,
    16, 16, 16, 23, 16, 0, 16, 15, 17, 17, 15, 1, 14, 14, 14, 0, 0, 0, 11, 11, 11, 11, 0, 12, 15, 1, 9, 13, 9, 0, 10,
    0, 8, 7, 7, 7, 7, 0, 6, 1, 5, 8, 5, 5, 9, 0, 0, 3, 3, 4, 3, 3, 3, 3, 0, 2, 2, 2, 2, 2, 2, 2]

/-- The loop's rounds. Irreducible, as `X3.rounds`. -/
@[irreducible] def rounds : List Instr := schedule order plain

/-- What follows the rounds in an iteration: the count moves to the next window, over a constant of this one. -/
def next : List Instr :=
  [.ldr .x .x16 .x30 32, .subImm .x .x16 .x16 1, .str .x .x16 .x30 80, .addImm .x .x30 .x30 48]

/-- `n` pairs of round constants from the table at `x16` to the pair's memory: the `src i`th at `dst i`. -/
def rcCopy (src dst : Nat → Nat) (n : Nat) : List Instr :=
  (List.range n).flatMap fun i => [.ldrqTbl .v31 .x16 (16 * src i) sym rcs, .strq .v31 .x0 (dst i)]

/-- The vector rounds' constants, from round `12 h` on. -/
def rcVec (h : Nat) : List Instr := rcCopy (6 * h + ·) (48 + 48 * ·) 6

/-- The general rounds' constants. -/
def rcGen : List Instr := rcCopy id (fun i => 64 + 48 * (i / 2) + 16 * (i % 2)) 12

/-- The third state's `n` lanes from `a` on, from and to memory at `x16`. -/
def loadFrom (a n : Nat) : List Instr := (List.range n).flatMap fun i => loadLane .x16 (a + i) (8 * (a + i))
def storeFrom (a n : Nat) : List Instr := (List.range n).flatMap fun i => storeLane .x16 (a + i) (8 * (a + i))

/-- The callee-saved registers the code writes, kept over lanes that are in registers. -/
def saveG : List Instr := (List.range 10).map fun i => .str .x (keptReg i) .x16 (8 * i)
def restoreG : List Instr := (List.range 10).map fun i => .ldr .x (keptReg i) .x16 (8 * i)

/-- The pair to vector registers, and the pointers to its memory. -/
def enter : List Instr :=
  Sha3.Vector.save .x2 0 ++ Neon.Pair.load .x0 ++
  ([.str .x .x1 .x0 336, .str .x .x2 .x0 344, .adrSym .x16 sym] : List Instr) ++ rcGen

/-- The third state to general registers: first the lanes whose registers the caller does not need kept. -/
def enterThird : List Instr :=
  ([.addImm .x .x17 .x0 0, .addImm .x .x16 .x1 0] : List Instr) ++ loadFrom 0 16 ++ saveG ++ loadFrom 16 9 ++
  ([.addImm .x .x30 .x17 0, .movz .x .x16 6 0, .str .x .x16 .x30 32] : List Instr)

def leave : List Instr :=
  ([.subImm .x .x17 .x30 288, .ldr .x .x16 .x17 336] : List Instr) ++
  (storeFrom 16 9 ++ restoreG ++ storeFrom 0 16 ++ ([.addImm .x .x0 .x17 0, .ldr .x .x2 .x0 344] : List Instr) ++
  (Neon.Pair.store .x0 ++ Sha3.Vector.restore .x2 0))

/-- The three states to registers, and the round constants to memory. -/
def enterAll : Prog isa :=
  .seq (.block enter) (.seq (.ite (.zero .x .x3) (.block (rcVec 0)) (.block (rcVec 1))) (.block enterThird))

/-- The function. -/
def code : Prog isa :=
  .seq enterAll (.seq (.loop (.seq (.block rounds) (.block next)) (.nonzero .x .x16)) (.block leave))

/-- Calls it on two states at `rb` and one `o₁` bytes after it, with 136 bytes of working space `o₂` bytes after it. -/
def call (rb : Reg) (o₁ o₂ : Nat) (h : BitVec 16) : Prog isa :=
  .seq (.block [.addImm .x .x2 rb o₂, .str .x .x30 .x2 128, .addImm .x .x0 rb 0, .addImm .x .x1 rb o₁, .movz .x .x3 h 0])
    (.seq (.call "vg_keccak_f1600_x2half_x1_sha3" code) (.block [.ldr .x .x30 rb (o₂ + 128)]))

end VG.Impl.Sha3.AArch64.Hybrid.Half
