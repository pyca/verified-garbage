module

public import VerifiedGarbage.TCB.PPC64LE.Isa
public import VerifiedGarbage.Impl.Sha3.Tables
public import VerifiedGarbage.Spec.Sha3

/-!
# Keccak-f[1600] on two interleaved states on PPC64LE

`vg_keccak_f1600_x2(states = r3, scratch = r4)` (`Proof/Sha3/X2Contract.lean`):
each 128-bit vector-scalar register holds the same lane of both states,
which `lxvd2x` loads 16 bytes at a time (state 0 in doubleword 0). The 25
lanes take all the registers the vector instructions cannot do without:
lanes 1–12 are in `v0`–`v11`, and lane 0 and lanes 13–24 in `vs0`–`vs12`,
which only the VSX logical instructions (`xxlogic`) reach. The column
parities are in `v12`–`v16`, and `v17`–`v19` are working registers.

A round (`core`, then `iota`):

* θ: the parities `C[x]`, and `D[x] = C[x - 1] ⊕ rot(C[x + 1], 1)` in
  their places (`dReg`), with the rotation count 1 in every doubleword of
  `v19` (`vspltisw`);
* ρ and π: π's permutation of lanes 1–24 is one cycle (`cyc`), which the
  code goes round once, each lane XORed with its column's `D` (θ) and
  rotated (`vrld`, the count from a table: `rotWords`) into the place of the
  next one, lane 0 only XORed with `D[0]`;
* χ, a plane at a time, with three working registers;
* ι: the round constant, from a table (`rcWords`, last round first), XORed
  into lane 0.

`vrld` takes its operands in vector registers alone, so a lane in `vs0`–`vs12`
is XORed with its `D` into a vector register, rotated there, and moved
(`xxlor`) to its place. Every rotation count is loaded from a static
(`lxvd2xTbl`), at an offset that a register keeps for the whole function
(`offReg`): the rotations of the cycle's first 12 steps from `rotSymA`, of
its other 12 from `rotSymB`, at `r5` and `r6`. The round constants are in
`rcSym`, at `r7`, and `r8` counts down through them, 16 bytes a round. The
offsets are in `r0`, `r9`–`r12` and `r14`–`r20`, whose values `scratch`
keeps meanwhile; the link register, which `adrSym` changes, waits in `r8`.

The loop runs two rounds an iteration, twelve times. No address or branch
depends on the states.
-/

@[expose] public section

namespace VG.Impl.Sha3.PPC64LE.X2

open VG.PPC64LE

/-! ## Registers -/

/-- The register of lane `i`. -/
def home (i : Nat) : VSR :=
  if 1 ≤ i ∧ i ≤ 12 then .v (VReg.ofNat (i - 1)) else .f (FReg.ofNat (if i = 0 then 0 else i - 12))

/-- The parity of column `x`. -/
def cReg (x : Nat) : VReg := VReg.ofNat (12 + x)

/-- θ's `D[x]`, where the code computes it. -/
def dReg (x : Nat) : VReg := [VReg.v13, .v14, .v15, .v17, .v12].getD x .v13

/-- The registers holding the offsets `16 k`, `k < 12`. -/
def offReg (k : Nat) : Reg :=
  [Reg.r0, .r9, .r10, .r11, .r12, .r14, .r15, .r16, .r17, .r18, .r19, .r20].getD k .r0

/-- The nonvolatile registers among them, and where `scratch` keeps them. -/
def slots : List (Reg × Nat) := [(.r14, 0), (.r15, 8), (.r16, 16), (.r17, 24), (.r18, 32), (.r19, 40), (.r20, 48)]

/-- A logical instruction: the vector one if every operand is a vector
register, else the VSX one. -/
def xx (op : VLogic) (d n m : VSR) : Instr :=
  match d, n, m with
  | .v d, .v n, .v m => .vop (.logic op d n m)
  | _, _, _ => .xxlogic op d n m

/-! ## The tables -/

/-- π's permutation of lanes 1–24, one cycle: π moves lane `cyc[k]` to the
place of lane `cyc[k + 1]` (and lane `cyc[23]` to that of `cyc[0]`). -/
def cyc : List Nat := [1, 10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6]

/-- The lanes the cycle's steps rotate, in order: the first is held until
the end, every other one goes into the place it left. -/
def srcs : List Nat := cyc.getD 0 0 :: (List.range 23).map fun k => cyc.getD (23 - k) 0

/-- Where each step's result goes (none for the first). -/
def dsts : List Nat := cyc.getD 0 0 :: (List.range 22).map fun k => cyc.getD (23 - k) 0

/-- A rotation count in both doublewords. -/
def pair (w : BitVec 64) : List (BitVec 64) := [w, w]

def rotSymA : String := "VG_KECCAK_X2_PPC64LE_ROT_A"
def rotSymB : String := "VG_KECCAK_X2_PPC64LE_ROT_B"
def rcSym : String := "VG_KECCAK_X2_PPC64LE_RC"

/-- The rotation counts of the cycle's steps `12 h` to `12 h + 11`. -/
def rotWords (h : Nat) : List (BitVec 64) :=
  ((srcs.drop (12 * h)).take 12).flatMap fun i => pair (BitVec.ofNat 64 (rhoOff i))

/-- The round constants, the last round's first. -/
def rcWords : List (BitVec 64) := (List.range 24).flatMap fun k => pair (Spec.Sha3.RC (23 - k))

/-- The rotation count of the cycle's step `n` into `v19`. -/
def loadRot (n : Nat) : Instr :=
  if n < 12 then .lxvd2xTbl .v19 .r5 (offReg n) rotSymA (rotWords 0)
  else .lxvd2xTbl .v19 .r6 (offReg (n - 12)) rotSymB (rotWords 1)

/-! ## A round -/

/-- θ: the parities, and the `D`s, `D[3]` first (`dReg`'s order). -/
def theta : List Instr :=
  ((List.range 5).flatMap fun x =>
    xx .xor (.v (cReg x)) (home x) (home (x + 5)) ::
      [2, 3, 4].map fun y => xx .xor (.v (cReg x)) (.v (cReg x)) (home (x + 5 * y))) ++
  .vop (.splatImm true .v19 1) ::
  [3, 1, 4, 2, 0].flatMap fun x =>
    [.vop (.rld (dReg x) (cReg ((x + 1) % 5)) .v19), .vop (.logic .xor (dReg x) (dReg x) (cReg ((x + 4) % 5)))]

/-- Step `n` of the cycle: lane `s` XORed with its `D` and rotated into
`d`'s place; the first (`n = 0`) into `v16`, held. -/
def step (n s d : Nat) : List Instr :=
  let t := if n = 0 then VReg.v16 else .v18
  loadRot n :: xx .xor (.v t) (home s) (.v (dReg (s % 5))) ::
    if n = 0 then [.vop (.rld t t .v19)]
    else match home d with
      | .v r => [.vop (.rld r t .v19)]
      | h => [.vop (.rld t t .v19), xx .or h (.v t) (.v t)]

/-- ρ and π, with lane 0's θ. -/
def rhoPi : List Instr :=
  xx .xor (home 0) (home 0) (.v (dReg 0)) ::
  ((List.range 24).flatMap fun n => step n (srcs.getD n 0) (if n = 0 then 0 else dsts.getD (n - 1) 0)) ++
  [xx .or (home (cyc.getD 1 0)) (.v .v16) (.v .v16)]

/-- χ on plane `y`, with `v13`–`v15` as working registers. -/
def chiPlane (y : Nat) : List Instr :=
  let b := fun x => home (5 * y + x)
  let t0 : VSR := .v .v13
  let t1 : VSR := .v .v14
  let t2 : VSR := .v .v15
  [xx .andc t0 (b 2) (b 1), xx .andc t1 (b 3) (b 2), xx .andc t2 (b 4) (b 3), xx .xor (b 2) (b 2) t2,
    xx .andc t2 (b 0) (b 4), xx .xor (b 3) (b 3) t2, xx .andc t2 (b 1) (b 0), xx .xor (b 4) (b 4) t2,
    xx .xor (b 0) (b 0) t0, xx .xor (b 1) (b 1) t1]

/-- θ, ρ, π and χ. -/
def core : List Instr := theta ++ rhoPi ++ (List.range 5).flatMap chiPlane

/-- ι, with the round constant at offset `r8`. -/
def iota : List Instr := [.lxvd2xTbl .v16 .r7 .r8 rcSym rcWords, xx .xor (home 0) (home 0) (.v .v16)]

/-- A round, the constant's offset first moved down to it. -/
def round : List Instr := .subi .r8 .r8 16 :: (core ++ iota)

/-! ## The function -/

/-- The base register and offset register of lane `i`: `r3`, `r5 = r3 + 192`
or `r6 = r3 + 384`. -/
def laneAt (i : Nat) : Reg × Reg :=
  if i < 12 then (.r3, offReg i) else if i < 24 then (.r5, offReg (i - 12)) else (.r6, offReg 0)

/-- A working register for lane `i`'s move. -/
def tmp (i : Nat) : VReg := VReg.ofNat (12 + i % 8)

/-- Lane `i` of both states into its register. -/
def loadLane (i : Nat) : List Instr :=
  match home i with
  | .v r => [.lxvd2x r (laneAt i).1 (laneAt i).2]
  | h => [.lxvd2x (tmp i) (laneAt i).1 (laneAt i).2, xx .or h (.v (tmp i)) (.v (tmp i))]

/-- Lane `i` of both states from its register. -/
def storeLane (i : Nat) : List Instr :=
  match home i with
  | .v r => [.stxvd2x r (laneAt i).1 (laneAt i).2]
  | h => [xx .or (.v (tmp i)) h h, .stxvd2x (tmp i) (laneAt i).1 (laneAt i).2]

/-- The lanes' bases. -/
def bases : List Instr := [.addi .r5 .r3 192, .addi .r6 .r3 384]

/-- Our caller's registers into `scratch`. -/
def saves : List Instr := slots.map fun (r, d) => .store .d r .r4 d

/-- The offsets. -/
def offsets : List Instr := (List.range 12).map fun k => .li (offReg k) (16 * k)

/-- The lanes into their registers. -/
def loads : List Instr := (List.range 25).flatMap loadLane

/-- The tables' addresses, the link register waiting in `r8`, and the
constants' offset past the last one. -/
def tables : List Instr :=
  [.mflr .r8, .adrSym .r5 rotSymA, .adrSym .r6 rotSymB, .adrSym .r7 rcSym, .mtlr .r8, .li .r8 384]

/-- The lanes back. -/
def stores : List Instr := (List.range 25).flatMap storeLane

/-- Our caller's registers back. -/
def restores : List Instr := slots.map fun (r, d) => .load .d r .r4 d

def enter : List Instr := saves ++ (offsets ++ (bases ++ (loads ++ tables)))

def exit : List Instr := bases ++ (stores ++ restores)

def code : Prog isa :=
  .seq (.block enter) (.seq (.loop (.block (round ++ round)) (.nonzero .d .r8)) (.block exit))

def name : String := "vg_keccak_f1600_x2"

end VG.Impl.Sha3.PPC64LE.X2
