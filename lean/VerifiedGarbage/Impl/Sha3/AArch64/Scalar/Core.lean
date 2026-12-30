module

public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Impl.Sha3.AArch64.Scalar.Round
public import VerifiedGarbage.Impl.Sha3.AArch64.RoundConstants
public import VerifiedGarbage.Impl.Sha3.AArch64.Callee
public import VerifiedGarbage.Impl.Sha3.AArch64.CallForm

/-!
# Keccak-f[1600] on AArch64, in general registers

`core` (the internal function `vg_keccak_f1600_lanes`) is two rounds, which its
callers run twelve times (`callCore`), on
the lanes in their registers (`Round.lean`), with three free registers, `x16`,
`x17` and `x30`, and the spilled lanes in a frame of 32 bytes on the stack,
at `[sp, #8k]`. So it names no register but the lanes', `x16`, `x17` and
`x30`, and none of them is `x28`, which Go's arm64 keeps its `g` in at every
instruction; spilling to memory rather than to vector registers keeps
general-to-vector moves, which compete with the rotated logical operations for
the same units, off the rounds, and addressing the frame by `sp` leaves `x30`
free. Its return address is in `v27` while it runs.

Its two round constants are in `v26` and `v30`, which the loop loads: it needs
them where a pointer, in `v28`, can advance through them. `prepare` copies them
(`constants`) over the state in memory, whose lanes are in registers then, one in
the place of each lane, so they need no memory of their own.

The functions around it keep the callee-saved registers they write (`x19`–`x27`
and `x30`, not `x28`, which nothing here writes) in `v16–v25` and their own
arguments in further vector registers, so that all the general registers they
may use are the lanes' and `core`'s:

* `permute(state = x0, scratch = x1)`, the permutation;
* `absorbBlocks(state = x0, rate = x1, data = x2, len = x3, scratch = x4)`,
  which absorbs all of `data`'s whole blocks (at least one) with the state in
  registers throughout, and returns the number of bytes left.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64.Scalar

open VG.AArch64
open VG.Impl.AArch64Schedule (schedule)
open VG.Impl.Sha3.AArch64.RoundConstants (rcs sym)

/-- The lanes spilled to the frame at `sp`. -/
def conf : Conf where
  temps := [.x16, .x17, .x30]
  lazy := true
  sp := ⟨fun k r => .strSp r (8 * k), fun k r => .ldrSp r (8 * k)⟩

/-- ι, with the round constant in `v`. -/
def iota (v : VReg) : List Instr := [.umov .x .x16 v 0, .logic .eor .x .x0 .x0 .x16]

/-- The order the instructions of an even round run in, but for ι's, found by timing many on Neoverse cores. -/
def evenOrder : List Nat :=
  [0, 16, 3, 3, 3, 4, 16, 7, 7, 7, 4, 0, 3, 0, 5, 0, 2, 2, 0, 1, 1, 1, 1, 5, 1, 7, 1, 17, 0, 0, 0, 9, 11, 1, 8, 13,
    0, 8, 0, 4, 2, 4, 7, 6, 1, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 0, 0, 0, 1, 23, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1]

/-- The order an odd round's run in. -/
def oddOrder : List Nat :=
  [4, 7, 0, 3, 3, 4, 4, 4, 9, 3, 3, 3, 3, 3, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0, 3, 0, 0, 2, 10, 16, 1, 6, 13,
    10, 0, 1, 5, 5, 4, 4, 5, 4, 2, 1, 1, 26, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    2, 1, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]

/-- An even round, but for ι. Irreducible, like `odd`, so that only the kernel evaluates it (`Hybrid.X3.rounds`). -/
@[irreducible] def even : List Instr := schedule evenOrder (conf.round 0)

/-- An odd round, but for ι. -/
@[irreducible] def odd : List Instr := schedule oddOrder (conf.round 1)

/-- Round `r` of two, but for ι: `even` and `odd` are definitions of their own so that the kernel evaluates each once,
not at each of the 24 rounds. -/
def round (r : Nat) : List Instr := if r = 0 then even else odd

/-- Two rounds, as a function: a block in a frame of its own, as `Impl.Frame.AArch64.leafOk` needs. -/
def coreCode : List Instr :=
  ([.vop (.dup .d2 .v27 .x30)] : List Instr) ++ (round 0 ++ iota .v26 ++ (round 1 ++ iota .v30)) ++
  ([.umov .x .x30 .v27 0] : List Instr)

/-- Two rounds, in their frame. -/
def core : Prog isa := .frame (.alloc 32) (.block coreCode) (.free 32)

def coreName : String := "vg_keccak_f1600_lanes"

/-- The next two rounds' constants, `stride` bytes apart. -/
def next (stride : Nat) : List Instr :=
  [.umov .x .x16 .v28 0, .ldr .x .x17 .x16 0, .vop (.dup .d2 .v26 .x17), .ldr .x .x17 .x16 stride,
    .vop (.dup .d2 .v30 .x17), .addImm .x .x16 .x16 (2 * stride), .vop (.dup .d2 .v28 .x16)]

/-- `x17` is zero after the last round: the constants end `24 * stride + off` bytes from the address in `b`. -/
def left (b : VReg) (stride off : Nat) : List Instr :=
  [.umov .x .x16 .v28 0, .umov .x .x17 b 0, .addImm .x .x17 .x17 (24 * stride + off), .sub .x .x17 .x17 .x16]

/-- The 24 rounds. -/
def callCore (b : VReg) (stride off : Nat) : Prog isa :=
  .loop (.seq (.block (next stride)) (.seq (.call coreName core) (.block (left b stride off)))) (.nonzero .x .x17)

/-- The callee-saved registers the code writes: all but `x28` (`Hybrid.X3.saveG` saves them to memory). -/
def keptReg (i : Nat) : Reg :=
  [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x30].getD i .x19

/-- Where register `i` of them is kept. -/
def keptVec (i : Nat) : VReg :=
  [VReg.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25].getD i .v16

def save : List Instr := (List.range 10).map fun i => .vop (.dup .d2 (keptVec i) (keptReg i))
def restore : List Instr := (List.range 10).map fun i => .umov .x (keptReg i) (keptVec i) 0

/-- Load lane `i` from `[b, #off]`, pending its rotation. -/
def loadLane (b : Reg) (i off : Nat) : List Instr :=
  ([.ldr .x (lreg i) b off] : List Instr) ++ if pend i = 0 then [] else [.ror .x (lreg i) (lreg i) (pend i)]

/-- Store lane `i` at `[b, #off]`. -/
def storeLane (b : Reg) (i off : Nat) : List Instr :=
  (if pend i = 0 then [] else [.ror .x (lreg i) (lreg i) (64 - pend i)]) ++ ([.str .x (lreg i) b off] : List Instr)

/-- Load the state at `b`, whose lane `i` is at `stride i + off`. -/
def load (b : Reg) (stride off : Nat) : List Instr := (List.range 25).flatMap fun i => loadLane b i (stride * i + off)

/-- Store it. -/
def store (b : Reg) (stride off : Nat) : List Instr := (List.range 25).flatMap fun i => storeLane b i (stride * i + off)

/-- The round constants, in the places of the first 24 lanes of the state at `b`. -/
def constants (b : Reg) (stride off : Nat) : List Instr :=
  ([.adrSym .x30 sym] : List Instr) ++
  (List.range 24).flatMap fun i => [.ldrTbl .x .x17 .x30 (8 * i) sym rcs, .str .x .x17 b (stride * i + off)]

/-- Where the first of them is. -/
def cursor (b : Reg) (off : Nat) : List Instr := [.addImm .x .x17 b off, .vop (.dup .d2 .v28 .x17)]

/-- Load the state at `b`, and put the round constants in its place. -/
def prepare (b : Reg) (stride off : Nat) : List Instr := load b stride off ++ (constants b stride off ++ cursor b off)

/-- The permutation, but for its frame record: `v29` holds `state`. -/
def permuteMain : Prog isa :=
  .seq (.block (save ++ [.vop (.dup .d2 .v29 .x0), .umov .x .x16 .v29 0] ++ prepare .x16 8 0))
  (.seq (callCore .v29 8 0) (.block (([.umov .x .x16 .v29 0] : List Instr) ++ store .x16 8 0 ++ restore)))

/-- The permutation. -/
def permute : Prog isa := Impl.Frame.AArch64.framed permuteMain

/-- Lane `i` of the data at `x16` XORed into the state. -/
def xorLane (i : Nat) : List Instr := [.ldr .x .x17 .x16 (8 * i), eor (lreg i) (lreg i) .x17 (pend i)]

/-- Lanes `a … b - 1` of the data. -/
def xorLanes (a b : Nat) : List Instr := (List.range (b - a)).flatMap fun k => xorLane (a + k)

/-- Skip `c` if the rate (in `v0`) is `rate`. -/
def unlessRate (rate : Nat) (c : Prog isa) : Prog isa :=
  .seq (.block [.umov .x .x17 .v0 0, .subImm .x .x17 .x17 rate]) (.ite (.zero .x .x17) (.block []) c)

/-- A block of the data at `x16` XORed into the state, `v0` holding the rate. -/
def xorBlock : Prog isa :=
  .seq (.block (xorLanes 0 9))
  (unlessRate 72 (.seq (.block (xorLanes 9 13))
  (unlessRate 104 (.seq (.block (xorLanes 13 17))
  (unlessRate 136 (.seq (.block (xorLanes 17 18))
  (unlessRate 144 (.block (xorLanes 18 21)))))))))

/-- A block absorbed: `v1` holds the pointer to the data left, `v2` its length;
then `x17` is zero if another whole block is left. -/
def absorbStep : Prog isa :=
  .seq (.block [.umov .x .x16 .v1 0])
  (.seq xorBlock
  (.seq (.block [.umov .x .x16 .v1 0, .umov .x .x17 .v0 0, .add .x .x16 .x16 .x17, .vop (.dup .d2 .v1 .x16),
    .umov .x .x17 .v29 0, .vop (.dup .d2 .v28 .x17)])
  (.seq (callCore .v29 8 0)
    (.block [.umov .x .x16 .v2 0, .umov .x .x17 .v0 0, .sub .x .x16 .x16 .x17, .vop (.dup .d2 .v2 .x16),
      .sub .x .x17 .x16 .x17, .lsr .x .x17 .x17 63]))))

/-- The absorption, but for its frame record. -/
def absorbBlocksMain : Prog isa :=
  .seq (.block (save ++ [.vop (.dup .d2 .v29 .x0), .vop (.dup .d2 .v0 .x1),
    .vop (.dup .d2 .v1 .x2), .vop (.dup .d2 .v2 .x3), .umov .x .x16 .v29 0] ++ prepare .x16 8 0))
  (.seq (.loop absorbStep (.zero .x .x17))
    (.block (([.umov .x .x16 .v29 0] : List Instr) ++ store .x16 8 0 ++ restore ++ ([.umov .x .x0 .v2 0] : List Instr))))

/-- The absorption of whole blocks. -/
def absorbBlocks : Prog isa := Impl.Frame.AArch64.framed absorbBlocksMain

/-- The sponge's callee. -/
def callee : Callee where
  name := "vg_keccak_f1600"
  code := permute
  suffix := ""
  clear := Callee.generalClear
  blocks := some ("vg_keccak_absorb_blocks", absorbBlocks)

/-- The same, with paired states permuted with FEAT_SHA3's instructions, for
the functions that permute both. -/
def pairs : Callee := { callee with pairedSha3 := true, fnSuffix := "_x2_sha3", threeStates := true }

end VG.Impl.Sha3.AArch64.Scalar
