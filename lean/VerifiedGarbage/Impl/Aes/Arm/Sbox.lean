module

public import VerifiedGarbage.Impl.Aes.Circuit
public import VerifiedGarbage.TCB.Arm.Isa

/-!
# The bitsliced AES S-box on ARMv7

The registers of eight bit slices, short forms of the instructions on them
and on slots of the scratch buffer, and the S-box's circuit and its inverse's
on the slices (slice `j` holds bit `j` of 32 bytes), from `q 0 … q 7` to
`p 0 … p 7`, the registers MixColumns takes them from.

The circuits are `Circuit.sbox`, less its constant, and a circuit of the
inverse made the same way (113 gates). An instruction computes a gate, stores
a wire in one of slots 0–11 or loads one, in an order found by a search for
one with few stores and loads, in the 12 registers there are besides the
scratch buffer's base and the frame pointer `r11`; where a wire the code no longer holds is a sum of two
it does, it computes that sum again instead of loading the wire. The proofs
check the code on all 256 inputs.
-/

@[expose] public section

namespace VG.Impl.Aes.Arm

open VG.Arm

/-! ## Registers -/

/-- The slices before SubBytes: bit `j` is in `q j`. -/
def q : Nat → Reg
  | 0 => .r0 | 1 => .r1 | 2 => .r2 | 3 => .r3 | 4 => .r4 | 5 => .r5 | 6 => .r6 | _ => .r7

/-- The slices after SubBytes: bit `j` is in `p j`. -/
def p : Nat → Reg
  | 0 => .r1 | 1 => .r2 | 2 => .r3 | 3 => .r4 | 4 => .r5 | 5 => .r6 | 6 => .r7 | _ => .lr

/-- The scratch buffer's base. -/
def sb : Reg := .r8

/-- The round keys' pointer, between the layers that use the register. -/
def kp : Reg := .r9

def t0 : Reg := .r10
def t1 : Reg := .r12

/-! ## Short forms -/

def movR (d s : Reg) : Instr := .mov d (.reg s)
def eorR (d n m : Reg) : Instr := .dp .eor d n (.reg m)
def andR (d n m : Reg) : Instr := .dp .and d n (.reg m)
def rorOp (r : Reg) (n : Nat) : Op2 := .shifted r .ror n
def lsrOp (r : Reg) (n : Nat) : Op2 := .shifted r .lsr n
/-- Slot `k` of the scratch buffer. -/
def ldS (t : Reg) (k : Nat) : Instr := .ldr t sb (4 * k)
def stS (k : Nat) (t : Reg) : Instr := .str t sb (4 * k)
/-- A 32-bit constant. -/
def imm32 (d : Reg) (v : BitVec 32) : List Instr :=
  [.movw d (v.extractLsb' 0 16), .movt d (v.extractLsb' 16 16)]

/-! ## The S-boxes -/

/-- The S-box with `{63}` added to its output, from `q j` to `p j`. -/
def subBytes : List Instr := [
  eorR .lr .r5 .r2, eorR .r3 .r6 .r3, eorR .r3 .r3 .r7, eorR .r12 .r3 .r1, eorR .r1 .lr .r1,
  eorR .r0 .r1 .r0, stS 0 .r0, eorR .r10 .r0 .r7, stS 1 .r10, eorR .r3 .r3 .r4, stS 2 .r3,
  andR .r10 .r10 .r3, eorR .r3 .r3 .r1, stS 3 .r3, eorR .lr .r10 .lr, eorR .r9 .r0 .r12, stS 4 .r9,
  eorR .r5 .r9 .r5, stS 5 .r5, andR .r3 .r0 .r3, eorR .r10 .r12 .r4, stS 6 .r10, eorR .r0 .r5 .r10,
  stS 7 .r0, eorR .r2 .r0 .r2, stS 8 .r2, andR .r10 .r10 .r2, eorR .r2 .r2 .r6, stS 9 .r2,
  eorR .r12 .r3 .r12, andR .r2 .r0 .r2, eorR .r2 .r2 .r12, andR .r12 .r5 .r6, eorR .r3 .r12 .r3,
  eorR .r4 .r9 .r4, eorR .r0 .r5 .r1, eorR .r5 .r5 .r7, eorR .r3 .r0 .r3, andR .r12 .r4 .r9,
  eorR .r0 .r1 .r6, eorR .r9 .r0 .r9, eorR .r4 .r5 .r4, eorR .lr .r12 .lr, andR .r0 .r5 .r0,
  eorR .r0 .r0 .r10, eorR .r3 .r0 .r3, eorR .r12 .r0 .r12, eorR .r0 .r12 .r6, andR .r12 .r4 .r9,
  eorR .r10 .r12 .r10, andR .r12 .r7 .r1, eorR .r2 .lr .r2, eorR .r12 .r0 .r12, eorR .lr .r10 .lr,
  eorR .r0 .r12 .r5, andR .r10 .r0 .lr, eorR .r12 .r3 .r10, andR .r12 .r12 .r2, eorR .r2 .r2 .lr,
  eorR .r12 .r12 .r2, andR .r7 .r12 .r7, stS 10 .r7, eorR .r7 .r0 .r3, eorR .r0 .r10 .r2,
  eorR .r10 .r12 .r0, andR .r2 .r2 .r10, andR .r10 .r7 .r0, eorR .lr .r2 .lr, eorR .r3 .r10 .r3,
  ldS .r10 5, andR .r10 .lr .r10, stS 11 .r10, eorR .r10 .lr .r12, eorR .r2 .r2 .r0, eorR .r0 .r1 .r6,
  andR .r0 .r10 .r0, andR .r1 .r12 .r1, andR .r6 .lr .r6, andR .r2 .r3 .r2, eorR .r2 .r2 .r7,
  eorR .r1 .r0 .r1, andR .r7 .r2 .r9, eorR .r12 .r2 .r10, eorR .r9 .r4 .r5, andR .r9 .r12 .r9,
  andR .r5 .r10 .r5, andR .r4 .r2 .r4, eorR .r10 .r2 .r3, eorR .lr .r10 .lr, ldS .r2 6,
  andR .r2 .lr .r2, eorR .r6 .r6 .r0, ldS .r0 4, andR .r0 .r12 .r0, eorR .r0 .r0 .r1, eorR .r4 .r4 .r2,
  eorR .r9 .r9 .r4, eorR .r5 .r2 .r5, ldS .r2 2, andR .r2 .r3 .r2, eorR .r2 .r2 .r1, eorR .r1 .r7 .r2,
  ldS .r2 1, andR .r2 .r3 .r2, ldS .r3 10, eorR .r3 .r9 .r3, eorR .r2 .r9 .r2, ldS .r9 8,
  andR .r9 .lr .r9, eorR .lr .lr .r12, ldS .r12 9, andR .r12 .r10 .r12, eorR .r7 .r12 .r7, ldS .r12 7,
  andR .r10 .r10 .r12, eorR .r4 .r10 .r4, eorR .r9 .r2 .r9, eorR .r3 .r10 .r3, eorR .r10 .r7 .r6,
  eorR .r6 .r1 .r2, eorR .r1 .r1 .r4, eorR .r5 .r6 .r5, eorR .r7 .r7 .r9, ldS .r4 0, andR .r4 .lr .r4,
  ldS .r12 3, andR .r12 .lr .r12, eorR .r5 .r5 .r4, eorR .r1 .r1 .r4, eorR .r5 .r5 .r3,
  eorR .lr .r9 .r0, eorR .r4 .r10 .lr, eorR .r4 .r4 .r2, ldS .r9 11, eorR .r3 .r9 .r3,
  eorR .r7 .r7 .r3, eorR .r7 .r7 .r12]

/-- The inverse S-box of the input with `{63}` added, from `q j` to `p j`. -/
def invSubBytes : List Instr := [
  eorR .lr .r7 .r6, eorR .r10 .r4 .r2, eorR .r9 .r5 .r4, eorR .r4 .r9 .r1, eorR .r1 .r4 .r6, stS 0 .r1,
  eorR .r6 .r1 .r5, stS 1 .r6, eorR .r12 .lr .r0, stS 2 .r12, eorR .r5 .r4 .r2, eorR .r3 .r4 .r3,
  stS 3 .r3, andR .r4 .r6 .r12, eorR .r6 .r3 .r6, stS 4 .r6, eorR .r12 .r12 .r1, stS 5 .r12,
  andR .r1 .r3 .r1, andR .r12 .r6 .r12, eorR .r0 .r10 .r0, eorR .r4 .r1 .r4, eorR .lr .r0 .lr,
  stS 6 .lr, eorR .r7 .r6 .r7, stS 7 .r7, eorR .r1 .r12 .r1, eorR .r12 .r1 .r9, eorR .r1 .r1 .r5,
  eorR .r5 .r7 .r5, eorR .r9 .r4 .r2, eorR .r4 .r0 .r4, eorR .r2 .lr .r2, eorR .r0 .r7 .lr, stS 8 .r0,
  eorR .r3 .r2 .r3, stS 9 .r3, eorR .r6 .r5 .r6, andR .r7 .r3 .r7, eorR .r3 .r3 .r6, stS 10 .r3,
  andR .lr .r3 .lr, eorR .r3 .r2 .r5, eorR .r1 .r7 .r1, ldS .r7 5, eorR .r7 .r0 .r7, andR .r5 .r5 .r7,
  eorR .r1 .lr .r1, eorR .r4 .r5 .r4, andR .r5 .r6 .r0, eorR .lr .lr .r9, andR .r0 .r3 .r10,
  eorR .r7 .r7 .r10, andR .r9 .r2 .r7, eorR .r5 .r5 .lr, eorR .r4 .r4 .r0, andR .lr .r4 .r5,
  eorR .r12 .r0 .r12, eorR .r9 .r12 .r9, eorR .r0 .r5 .r1, eorR .r4 .r4 .r9, eorR .r12 .r9 .lr,
  eorR .lr .lr .r1, andR .r12 .r12 .r0, andR .r0 .r4 .lr, eorR .r12 .r12 .r1, eorR .r9 .r0 .r9,
  eorR .r0 .r12 .lr, andR .r1 .r1 .r0, eorR .r5 .r1 .r5, eorR .r1 .lr .r1, eorR .lr .r3 .r2,
  andR .lr .r5 .lr, andR .r1 .r9 .r1, eorR .r0 .r7 .r10, andR .r0 .r5 .r0, eorR .r5 .r5 .r12,
  andR .r2 .r5 .r2, andR .r10 .r12 .r10, eorR .r1 .r1 .r4, eorR .r4 .r1 .r9, andR .r3 .r12 .r3,
  eorR .r12 .r9 .r12, andR .r7 .r5 .r7, andR .r6 .r4 .r6, eorR .r0 .r0 .r7, stS 11 .r0,
  eorR .r0 .lr .r3, eorR .r10 .r7 .r10, eorR .r7 .r2 .r3, eorR .r5 .r1 .r5, ldS .r3 6,
  andR .r3 .r9 .r3, eorR .r6 .lr .r6, eorR .lr .r3 .r10, ldS .r10 10, andR .r9 .r9 .r10,
  eorR .r10 .r6 .r2, ldS .r2 0, andR .r2 .r5 .r2, ldS .r6 8, andR .r4 .r4 .r6, eorR .r6 .r2 .r3,
  ldS .r2 9, andR .r2 .r1 .r2, eorR .r3 .lr .r2, ldS .lr 7, andR .r1 .r1 .lr, eorR .lr .r3 .r1,
  eorR .r3 .r10 .lr, eorR .r6 .r6 .r4, eorR .lr .lr .r9, eorR .r9 .r1 .r4, ldS .r1 1,
  andR .r4 .r12 .r1, eorR .r1 .lr .r7, eorR .r4 .r4 .r0, eorR .r7 .r5 .r12, ldS .r0 3,
  andR .r0 .r5 .r0, ldS .r5 4, andR .r5 .r7 .r5, eorR .lr .r5 .lr, ldS .r5 2, andR .r12 .r12 .r5,
  ldS .r5 5, andR .r5 .r7 .r5, eorR .r12 .r1 .r12, eorR .r7 .r5 .r12, eorR .r4 .r0 .r4,
  eorR .r5 .r9 .r7, ldS .r9 11, eorR .r9 .r4 .r9, eorR .r7 .r7 .r9, eorR .r6 .r12 .r6,
  eorR .r12 .r6 .r2, eorR .r2 .r6 .r7, eorR .r6 .lr .r0, eorR .lr .r12 .r10]

/-- As `subBytes`, in place in `q j`, keeping `kp`: for the key expansion
and SEED, which have their own uses for it. -/
def subBytesQ : List Instr := [
  eorR .r2 .r5 .r2, eorR .r12 .r2 .r1, stS 0 .r12, eorR .r10 .r12 .r6, eorR .r0 .r12 .r0, stS 1 .r0,
  eorR .r6 .r0 .r7, stS 2 .r6, eorR .r3 .r3 .r10, eorR .r3 .r3 .r7, eorR .lr .r3 .r4, stS 3 .lr,
  eorR .r12 .r3 .r2, stS 4 .r12, andR .lr .r0 .lr, eorR .r0 .r12 .r0, stS 5 .r0, eorR .r12 .r12 .r4,
  stS 6 .r12, eorR .r1 .r12 .r1, stS 7 .r1, eorR .r5 .r0 .r5, eorR .r4 .r0 .r4, stS 8 .r4,
  andR .r6 .r6 .r1, eorR .r2 .r6 .r2, eorR .r6 .r0 .r10, stS 9 .r6, eorR .r3 .r4 .r3, stS 10 .r3,
  andR .r3 .r12 .r3, eorR .r12 .r12 .r5, stS 11 .r12, eorR .r1 .r6 .r1, stS 12 .r1, andR .r1 .r12 .r1,
  eorR .r12 .r5 .r7, andR .r0 .r4 .r0, eorR .r4 .r4 .r12, stS 13 .r4, andR .r4 .r4 .r6,
  eorR .r6 .r2 .r0, eorR .r4 .r3 .r4, eorR .r2 .r5 .lr, eorR .lr .lr .r4, eorR .r4 .r6 .r4, ldS .r6 0,
  andR .r7 .r7 .r6, eorR .r0 .r0 .r7, eorR .r2 .r2 .r6, eorR .lr .lr .r1, andR .r1 .r12 .r10,
  ldS .r7 4, eorR .r7 .lr .r7, eorR .r0 .r0 .r12, eorR .r1 .r3 .r1, eorR .r3 .r10 .r6,
  eorR .r0 .r0 .r3, eorR .r2 .r2 .r1, andR .r6 .r5 .r3, eorR .r0 .r0 .r1, eorR .r1 .r2 .r6,
  andR .lr .r0 .r4, eorR .r2 .r4 .r7, eorR .r0 .r0 .r1, eorR .r6 .r1 .lr, andR .r2 .r6 .r2,
  eorR .r2 .r7 .r2, eorR .r6 .r7 .lr, andR .lr .r0 .r6, eorR .r1 .r1 .lr, eorR .lr .r6 .r2,
  andR .r7 .r7 .lr, eorR .lr .r4 .r7, eorR .r4 .r6 .r7, eorR .r7 .lr .r2, andR .r4 .r1 .r4,
  eorR .r6 .r12 .r5, andR .r6 .r2 .r6, andR .r5 .lr .r5, eorR .r5 .r6 .r5, andR .r12 .r7 .r12,
  andR .r3 .lr .r3, eorR .lr .r4 .r0, eorR .r0 .r1 .lr, ldS .r4 13, andR .r4 .lr .r4,
  andR .r10 .r7 .r10, eorR .r7 .lr .r7, eorR .r12 .r12 .r6, ldS .r6 9, andR .r6 .lr .r6, ldS .lr 0,
  andR .lr .r2 .lr, eorR .r10 .r10 .lr, eorR .r2 .r1 .r2, eorR .lr .r3 .lr, eorR .r3 .r4 .r12,
  ldS .r12 11, andR .r12 .r0 .r12, eorR .r5 .r5 .r12, stS 14 .r5, ldS .r5 12, andR .r0 .r0 .r5,
  ldS .r5 7, andR .r5 .r1 .r5, eorR .r0 .r0 .r6, eorR .r6 .r5 .r6, ldS .r5 2, andR .r1 .r1 .r5,
  ldS .r5 1, andR .r5 .r2 .r5, eorR .r5 .r12 .r5, ldS .r12 3, andR .r12 .r2 .r12, eorR .r6 .r6 .r10,
  eorR .r12 .r12 .r0, eorR .lr .lr .r0, eorR .r2 .r2 .r7, ldS .r0 6, andR .r0 .r2 .r0,
  eorR .r4 .r0 .r4, eorR .r0 .r5 .r6, eorR .r3 .r1 .r3, eorR .r0 .r0 .r4, ldS .r5 10, andR .r2 .r2 .r5,
  ldS .r5 8, andR .r5 .r7 .r5, eorR .lr .lr .r2, eorR .r5 .r4 .r5, eorR .r4 .r3 .r0, ldS .r3 5,
  andR .r3 .r7 .r3, eorR .r1 .r5 .r1, eorR .r7 .r1 .r2, eorR .r12 .r12 .r7, ldS .r2 14,
  eorR .r2 .r2 .r5, eorR .r10 .r3 .r10, eorR .r3 .lr .r3, eorR .r5 .r6 .r1, eorR .r6 .r12 .r2,
  eorR .r7 .r10 .r7]

/-- `{63}` added to the bytes. -/
def add63 : List Instr := ([0, 1, 5, 6] : List Nat).map fun j => .mvn (q j) (.reg (q j))

/-- The S-box on the slices in `q 0 … q 7`, in place. -/
def sboxCode : List Instr := subBytesQ ++ add63

/-! ## What the other ciphers' S-boxes are allocated with -/

/-- The registers and slots besides the slices'. -/
def sboxFree : List Reg := [.r10, .r11, .r12, .lr]
def onesSlot : Nat := 0
def spillSlots : List Nat := List.range' 1 31

end VG.Impl.Aes.Arm
