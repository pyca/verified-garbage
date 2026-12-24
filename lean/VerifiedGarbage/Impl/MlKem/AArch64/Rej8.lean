module

public import VerifiedGarbage.Impl.MlKem.AArch64.Lay

/-! # Eight-candidate rejection sampling for AArch64 ML-KEM

Each vector step decodes twelve stream bytes into eight candidates, stores
those below `q` first and advances the output by their count. There is no
scalar tail: a step also runs with room for fewer than eight coefficients,
and may store up to 32 bytes past the polynomial's 512, inside its 1,024-byte
slot. The loop takes two steps an iteration. The table index depends only
on the public matrix seed. A caller provides four readable padding bytes
following the stream and must clear any unwritten suffix on failure.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Rej8
open VG VG.AArch64 VG.Impl.MlKem.AArch64

def maskVec (v : VReg) (xs : List Nat) : List Instr :=
 let word (start : Nat) := (List.range 8).foldl (fun a i => a + (xs.getD (start+i) 255)*2^(8*i)) 0
 movImm .x9 (BitVec.ofNat 64 (word 0)) ++ [.vop (.dup .d2 v .x9)] ++
 movImm .x9 (BitVec.ofNat 64 (word 8)) ++ [.vop (.ins .d2 v 1 .x9)]
/-- Increasing indices of the candidates accepted by an eight-bit mask. -/
def acceptedLanes (mask : Nat) : List Nat :=
  (List.range 8).filter (fun i => (mask / 2^i)%2 == 1)

/-- Two byte indices for each accepted halfword, with TBL's zero index for
unused lanes. -/
def tableRow (mask : Nat) : List Nat :=
  (acceptedLanes mask).flatMap fun i => [2*i,2*i+1]

/-- One of the two words of a shuffle-table entry. -/
def tableWord (mask j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl
    (fun n i => n+(tableRow mask |>.getD (8*j+i) 255)*2^(8*i)) 0)

def tableWords : List (BitVec 64) :=
  (List.range 256).flatMap fun mask => (List.range 2).map (tableWord mask)
def rejConsts : List Instr :=
 maskVec .v16 [0,1,1,2,3,4,4,5,6,7,7,8,9,10,10,11] ++
 maskVec .v17 [255,15,0,0,255,15,0,0,255,15,0,0,255,15,0,0] ++
 maskVec .v20 [1,1,2,1,4,1,8,1,16,1,32,1,64,1,128,1] ++
 [.movz .x .x9 3329 0,.vop (.dup .h8 .v19 .x9),
 .movz .x .x9 0 0,.str .x .x9 .x19 1408,.adrSym .x16 "VG_MLKEM_REJ_SHUFFLE"]
/-- Decode twelve bytes into eight 12-bit halfwords: the two bytes of each
candidate into its halfword, then the low twelve bits of the even ones and
the high twelve of the odd ones (`bif` through the low-twelve-bit mask of
each word). -/
def parse : List Instr :=
 [.ldrq .v0 .x2 0,.vop (.tbl .v0 .v0 .v16),.vop (.shift .ushr .h8 .v1 .v0 4),
 .vop (.bsel .bif .v0 .v1 .v17)]

/-- Each accepted lane (below `q`) contributes its bit position and one count. -/
def accept : List Instr :=
 [.vop (.cmp .hi .h8 .v1 .v19 .v0),.vop (.logic .and .v1 .v1 .v20)]

/-- Sum the lane weights: the mask in the low byte, the count above it. Then
compact by the mask's row of the table, and advance both pointers. -/
def compact : List Instr :=
 [.vop (.addv .h8 .v1 .v1),.umov .w .x6 .v1 0,.ubfx .x7 .x6 0 8,.addShift .lsl .x .x7 .x16 .x7 4,
 .ldrq .v2 .x7 0,.vop (.tbl .v0 .v0 .v2),.strq .v0 .x3 0,
 .lsr .x .x6 .x6 8,.addShift .lsl .x .x3 .x3 .x6 1,.addImm .x .x2 .x2 12]

def rejEight : List Instr := parse ++ accept ++ compact

/-- After two steps: the chunks left, or none when `x3` has reached the
polynomial's end (`x15`). -/
def rejNext : List Instr :=
 [.sub .x .x6 .x3 .x15,.asr .x .x6 .x6 63,.subImm .x .x5 .x5 8,.logic .and .x .x5 .x5 .x6]

/-- The output pointer, moved back to the polynomial's end if it is past it,
and the coefficients still to accept. -/
def rejClamp : List Instr :=
 [.sub .x .x4 .x15 .x3,.asr .x .x6 .x4 63,.logic .and .x .x6 .x6 .x4,.add .x .x3 .x3 .x6,
 .sub .x .x4 .x4 .x6,.lsr .x .x4 .x4 1]

/-- Accept the candidates of the `x5` chunks at `x2` (a multiple of eight) as
the next coefficients at `x3`, of which `x4` are missing. `x0` is 1 when none
is missing after it. -/
def rejLoop : Prog isa :=
 .seq (.block [.addShift .lsl .x .x15 .x3 .x4 1])
 (.seq (.loop (.seq (.block rejEight) (.seq (.block rejEight) (.block rejNext))) (.nonzero .x .x5))
 (.block (rejClamp ++ [.subImm .x .x0 .x4 1,.lsr .x .x0 .x0 63])))

end VG.Impl.MlKem.AArch64.Rej8
