module

public import VerifiedGarbage.Impl.Sha3.AArch64.Neon.X2
public import VerifiedGarbage.Impl.AArch64Schedule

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
rounds and of two general rounds are interleaved (`order`); the loop's 12
iterations do 24 of each.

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
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)
open VG.Impl.Sha3.AArch64.RoundConstants (rcs sym)
open VG.Impl.Sha3.AArch64.Scalar (Conf lreg keptReg)

/-- ι of vector round `r` of the loop's body. -/
def vecIota (r : Nat) : List Instr :=
  [.ldrq .v31 .x30 48, .vop (.perm (if r = 0 then .trn1 else .trn2) .d2 .v31 .v31 .v31), .vop (.logic .eor .v0 .v0 .v31)]

/-- Two vector rounds. -/
def vecBody : List Instr := Sha3.Vector.round 2 8 0 ++ vecIota 0 ++ Sha3.Vector.round 2 8 1 ++ vecIota 1

/-- The general rounds: lanes spilled to memory at `x30`. -/
def conf : Conf where
  temps := [.x16, .x17]
  lazy := false
  sp := ⟨fun k r => .str .x r .x30 (8 * k), fun k r => .ldr .x r .x30 (8 * k)⟩

/-- ι of general round `r` of the loop's body. -/
def genIota (r : Nat) : List Instr := [.ldr .x .x16 .x30 (48 + 8 * r), .logic .eor .x .x0 .x0 .x16]

/-- Two general rounds. -/
def genBody : List Instr := conf.round 0 ++ genIota 0 ++ conf.round 1 ++ genIota 1

/-- Two rounds of all three states, in the order written. -/
def plain : List Instr := vecBody ++ genBody

/-- The order the instructions run in (`schedule`), found by timing many on Neoverse cores. -/
def order : List Nat :=
  [4, 159, 159, 159, 160, 160, 159, 11, 9, 157, 157, 0, 156, 3, 5, 154, 154, 154, 0, 6, 152, 2, 151, 155, 151,
    151, 0, 2, 149, 150, 150, 149, 0, 1, 147, 147, 147, 0, 0, 145, 145, 4, 147, 0, 0, 142, 142, 142, 162, 142,
    142, 142, 142, 0, 0, 140, 140, 140, 140, 13, 139, 140, 139, 14, 13, 138, 137, 13, 2, 135, 2, 136, 12, 135,
    12, 132, 136, 133, 4, 132, 131, 10, 0, 130, 129, 0, 8, 129, 129, 5, 7, 7, 126, 126, 124, 124, 3, 125, 125,
    125, 1, 124, 124, 5, 4, 1, 119, 119, 120, 119, 122, 122, 120, 3, 3, 3, 116, 116, 116, 116, 3, 5, 114, 1,
    113, 113, 113, 5, 112, 112, 112, 113, 1, 1, 0, 109, 109, 109, 109, 109, 109, 0, 108, 108, 0, 107, 1, 0, 105,
    105, 106, 0, 28, 0, 103, 111, 103, 103, 102, 102, 102, 0, 0, 0, 99, 99, 100, 1, 103, 0, 22, 96, 99, 0, 98,
    1, 0, 93, 95, 93, 93, 93, 0, 92, 92, 92, 93, 92, 0, 98, 91, 1, 0, 90, 89, 92, 0, 1, 87, 87, 13, 0, 1, 85,
    84, 84, 84, 84, 84, 85, 0, 1, 82, 83, 82, 82, 9, 0, 80, 0, 79, 79, 80, 11, 79, 78, 78, 7, 8, 77, 8, 75, 0,
    74, 74, 0, 73, 73, 6, 72, 72, 72, 5, 0, 70, 70, 70, 70, 70, 70, 70, 4, 4, 0, 6, 6, 65, 65, 76, 0, 10, 63, 5,
    62, 62, 63, 65, 62, 62, 62, 0, 4, 60, 60, 8, 60, 0, 58, 3, 57, 57, 57, 57, 4, 56, 56, 0, 0, 54, 0, 54, 53,
    56, 7, 52, 52, 52, 6, 51, 6, 8, 49, 49, 6, 48, 48, 7, 7, 3, 45, 46, 4, 46, 5, 45, 68, 47, 45, 45, 1, 1, 3,
    42, 42, 41, 41, 41, 41, 42, 1, 1, 40, 40, 0, 38, 38, 0, 0, 36, 36, 36, 36, 36, 36, 36, 0, 1, 0, 0, 3, 30,
    31, 31, 30, 30, 30, 1, 3, 0, 27, 27, 27, 28, 27, 0, 26, 0, 0, 0, 23, 23, 23, 0, 22, 22, 22, 22, 22, 0, 21,
    0, 20, 1, 0, 18, 18, 22, 0, 18, 17, 17, 17, 17, 1, 0, 15, 0, 0, 13, 0, 12, 12, 0, 11, 11, 11, 11, 0, 1, 9,
    9, 0, 8, 8, 1, 8, 7, 8, 0, 1, 6, 5, 0, 4, 4, 4, 0, 0, 2, 3, 2, 0, 0, 1]

/-- Two rounds of all three states. Irreducible, so that only the kernel evaluates them: `calls_framed`, reducing code
generic over what calls them, would otherwise reorder the list in the elaborator too. -/
@[irreducible] def rounds : List Instr := schedule order plain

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

open VG.Impl.Sha3.AArch64.Scalar (save restore prepare store callCore)

/-- One state after another, but for the frame record: `v29` and `v31` hold `states` and `state`. -/
def scalarMain : Prog isa :=
  .seq (.block (save ++ [.vop (.dup .d2 .v29 .x0), .vop (.dup .d2 .v31 .x1),
    .umov .x .x16 .v29 0] ++ prepare .x16 16 0))
  (.seq (callCore .v29 16 0)
  (.seq (.block (([.umov .x .x16 .v29 0] : List Instr) ++ store .x16 16 0 ++ prepare .x16 16 8))
  (.seq (callCore .v29 16 8)
  (.seq (.block (([.umov .x .x16 .v29 0] : List Instr) ++ store .x16 16 8 ++ ([.umov .x .x16 .v31 0] : List Instr) ++
    prepare .x16 8 0))
  (.seq (callCore .v31 8 0) (.block (([.umov .x .x16 .v31 0] : List Instr) ++ store .x16 8 0 ++ restore)))))))

/-- One state after another. -/
def scalar : Prog isa := Impl.Frame.AArch64.framed scalarMain

def code (sha3 : PairKernel) : Prog isa := match sha3 with
  | .general => scalar
  | .simd => vector

def name (sha3 : PairKernel) : String := match sha3 with
  | .simd => "vg_keccak_f1600_x3_sha3"
  | .general => "vg_keccak_f1600_x3"

end VG.Impl.Sha3.AArch64.Hybrid.X3
