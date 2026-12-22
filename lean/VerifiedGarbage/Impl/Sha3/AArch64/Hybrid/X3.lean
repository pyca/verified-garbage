module

public import VerifiedGarbage.Impl.Sha3.AArch64.Neon.X2
public import VerifiedGarbage.Impl.AArch64Weave

/-!
# Keccak-f[1600] on three states

`vg_keccak_f1600_x3(states = x0, state = x1, scratch = x2)`: on the two
interleaved at `states`, and on the one at `state`. Without FEAT_SHA3, one
after another in general registers.

With it, the two in vector registers (as `Neon/X2.lean`) and the third in
general registers, whose rounds then run on units the first two leave idle.
They do ρ's rotations (`Conf.lazy := false`) rather than leave them pending:
it is more instructions, but vector code sets the pace, and some cores run
XORs of rotated operands at half the rate. The instructions of two vector
rounds and of two general rounds are interleaved (`AArch64Weave.weave`); the
loop's 12 iterations do 24 of each.

`x30` points to a window of the memory of the two states, which are in
registers: 32 bytes for the lanes the general rounds spill, the count of the
iterations left, and, 48 bytes in, the iteration's two round constants. It
advances by 16 bytes: the table ends 240 bytes in, and the callee-saved registers the code
writes and the pointers follow it. So the function needs no stack. The
general rounds have two free registers (`x16`, `x17`), so that no instruction
names `x28`, which Go's arm64 keeps its `g` in at every instruction.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64.Hybrid.X3

open VG.AArch64
open VG.Impl.AArch64Schedule (schedule)
open VG.Impl.AArch64Weave (weave)
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)
open VG.Impl.Sha3.AArch64.RoundConstants (rcs sym)
open VG.Impl.Sha3.AArch64.Scalar (Conf lreg keptReg)

/-- ι of vector round `r` of the loop's body. -/
def vecIota (r : Nat) : List Instr :=
  [.ldrq .v31 .x30 48, .vop (.perm (if r = 0 then .trn1 else .trn2) .d2 .v31 .v31 .v31), .vop (.logic .eor .v0 .v0 .v31)]

/-- Two vector rounds, in the order written. -/
def vecPlain : List Instr := Sha3.Vector.round 2 8 0 ++ vecIota 0 ++ Sha3.Vector.round 2 8 1 ++ vecIota 1

/-- The order their instructions run in. -/
def order : List Nat :=
  [4, 11, 0, 8, 3, 5, 0, 6, 2, 4, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 14, 13, 13, 15, 2, 12, 2, 12, 4, 10, 0, 0,
    8, 5, 7, 3, 6, 1, 4, 4, 1, 3, 5, 1, 2, 2, 6, 1, 3, 0, 0, 3, 1, 1, 1, 0, 0, 27, 0, 1, 0, 0, 0, 0, 21, 1,
    0, 0, 0, 1, 0, 0, 14, 0, 0, 1, 0, 0, 0, 8, 0, 0, 10, 8, 6, 0, 6, 6, 0, 4, 4, 0, 3, 6, 6, 0, 5, 9, 0, 4,
    8, 0, 3, 4, 0, 0, 0, 7, 6, 6, 8, 6, 3, 7, 4, 5, 1, 4, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 0, 3, 1, 3, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]

def vecBody : List Instr := schedule order vecPlain

/-- The general rounds: lanes spilled to memory at `x30`. -/
def conf : Conf where
  temps := [.x16, .x17]
  lazy := false
  sp := ⟨fun k r => .str .x r .x30 (8 * k), fun k r => .ldr .x r .x30 (8 * k)⟩

/-- ι of general round `r` of the loop's body. -/
def genIota (r : Nat) : List Instr := [.ldr .x .x16 .x30 (48 + 8 * r), .logic .eor .x .x0 .x0 .x16]

/-- Two general rounds. -/
def genBody : List Instr := conf.round 0 ++ genIota 0 ++ conf.round 1 ++ genIota 1

/-- Two rounds of all three states. -/
def rounds : List Instr := weave vecBody genBody

/-- After the table: the callee-saved registers the code writes (all but `x28`), then the pointers. -/
def saveG : List Instr := (List.range 10).map fun i => .str .x (keptReg i) .x0 (240 + 8 * i)
def restoreG : List Instr := (List.range 10).map fun i => .ldr .x (keptReg i) .x0 (240 + 8 * i)
def ptrs : List Instr := [.str .x .x1 .x0 320, .str .x .x2 .x0 328]

/-- The table of round constants, 48 bytes into the window's memory. -/
def rcStore : List Instr :=
  ([.adrSym .x16 sym] : List Instr) ++
  (List.range 12).flatMap fun k => [.ldrqTbl .v31 .x16 (16 * k) sym rcs, .strq .v31 .x0 (48 + 16 * k)]

/-- Load the third state: lane 1's register is its pointer's, so it is last. -/
def loadThird : List Instr :=
  ((List.range 25).filter (· != 1)).map (fun i => .ldr .x (lreg i) .x1 (8 * i)) ++ ([.ldr .x .x1 .x1 8] : List Instr)

def storeThird : List Instr :=
  ([.ldr .x .x16 .x30 128] : List Instr) ++ (List.range 25).map fun i => .str .x (lreg i) .x16 (8 * i)

/-- What follows the rounds in an iteration: the count moves to the next window, over a constant of this one. -/
def next : List Instr :=
  [.ldr .x .x16 .x30 32, .subImm .x .x16 .x16 1, .str .x .x16 .x30 48, .addImm .x .x30 .x30 16]

def enter : List Instr :=
  Sha3.Vector.save .x2 0 ++ Neon.Pair.load .x0 ++ saveG ++ ptrs ++ rcStore ++
  ([.movz .x .x16 12 0, .str .x .x16 .x0 32, .addImm .x .x30 .x0 0] : List Instr) ++ loadThird

def leave : List Instr :=
  storeThird ++ ([.subImm .x .x0 .x30 192, .ldr .x .x2 .x0 328] : List Instr) ++ restoreG ++ Neon.Pair.store .x0 ++
  Sha3.Vector.restore .x2 0

def vector : Prog isa :=
  .seq (.block enter) (.seq (.loop (.seq (.block rounds) (.block next)) (.nonzero .x .x16)) (.block leave))

open VG.Impl.Sha3.AArch64.Scalar (save restore load store callCore)

/-- One state after another, but for the frame record: `v29` and `v31` hold `states` and `state`. -/
def scalarMain : Prog isa :=
  .seq (.block (save ++ [.vop (.dup .d2 .v29 .x0), .vop (.dup .d2 .v31 .x1),
    .umov .x .x16 .v29 0] ++ load .x16 16 0))
  (.seq callCore
  (.seq (.block (([.umov .x .x16 .v29 0] : List Instr) ++ store .x16 16 0 ++ load .x16 16 8))
  (.seq callCore
  (.seq (.block (([.umov .x .x16 .v29 0] : List Instr) ++ store .x16 16 8 ++ ([.umov .x .x16 .v31 0] : List Instr) ++
    load .x16 8 0))
  (.seq callCore (.block (([.umov .x .x16 .v31 0] : List Instr) ++ store .x16 8 0 ++ restore)))))))

/-- One state after another. -/
def scalar (fr : Impl.Frame.AArch64.Frames := .rust) : Prog isa := link fr scalarMain

def code (sha3 : PairKernel) : Prog isa := match sha3 with
  | .general => scalar
  | .simd => vector
  | .generalGo => scalar .go

def name (sha3 : PairKernel) : String := match sha3 with
  | .simd => "vg_keccak_f1600_x3_sha3"
  | _ => "vg_keccak_f1600_x3"

end VG.Impl.Sha3.AArch64.Hybrid.X3
