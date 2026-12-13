module

public import VerifiedGarbage.Impl.TripleDes.RISCV64.Common
public import VerifiedGarbage.Impl.TripleDes.RISCV64.Feistel
public import VerifiedGarbage.Impl.Words.RISCV64
public import VerifiedGarbage.Impl.Words.RISCV64.Word64
public import VerifiedGarbage.Spec.TripleDes

/-!
# Scalar Triple DES blocks on RISC-V

The algorithm of the PPC64LE implementation (`Impl/TripleDes/PPC64LE/Block.lean`),
one block at a time, but with the round function of `Feistel.lean`, which
looks the eight S-boxes up at once in the 64 lanes of a word: `block dp
doff` runs the block at `doff(dp)` in place through three DES passes, with a
frame at `sb` (`s4`, a multiple of 16) that holds the three DES schedules
from byte `keyOff` on (`keySlot`), as the modes and ECB copy them there.
The copy is laid out so that each pass takes its 16 keys in order, and the
next pass's start where the last one ended (`Proof/TripleDes/Laid.lean`):
for encryption or decryption, so that one block function does both. The two
32-bit Feistel halves stay in `a1` (L) and `a2` (R). The three passes share
IP and FP, and one loop runs them. `a4` counts the rounds, `a3` points at
the round key and `a6` counts the passes left. Slots 7–12
of the frame save `s5`–`s10`, which the round function uses, and slots
15–69 hold its words of constants, which the block stores first
(`storeConsts`). Only temporaries, argument registers other than `a0`, and
those saved registers are written, so that a caller can keep public values
(a frame's base, a data pointer, a count) in `s1`–`s4` across a block: the
taint analysis cannot follow a value through memory. Round counters and key
addresses are public. The block is accessed a byte at a time, as it may be
anywhere.
-/

@[expose] public section

namespace VG.Impl.TripleDes.RISCV64

open VG.RISCV64
open VG.Impl.Words.RISCV64 (loadBE64 storeBE)
def lReg : Reg := .a1
def rReg : Reg := .a2
def kp : Reg := .a3
def cnt : Reg := .a4
def passes : Reg := .a6

/-- The first byte of the schedules' copy in the frame, after the round
function's words of constants (slots 15–69). -/
def keyOff : Nat := 560

/-- The registers the block saves for its caller, and their slots' offsets. -/
def savedSlots : List (Reg × Nat) :=
  [(.s5, 56), (.s6, 64), (.s7, 72), (.s8, 80), (.s9, 88), (.s10, 96)]

def blockSave : List Instr := savedSlots.map fun (r, d) => .store .d r sb d
def blockRestore : List Instr := savedSlots.map fun (r, d) => .load .d r sb d

/-- Load the block big-endian, apply IP, and split it into L and R. -/
def blockLoad (dp : Reg) (doff : Nat) : List Instr :=
  loadBE64 .t0 .t1 dp doff ++ permuteCode Spec.TripleDes.ip 64 .t2 .t0 .t3 ++
    ([.shift .srl .d lReg .t2 32, .shift .sll .d rReg .t2 32, .shift .srl .d rReg rReg 32] :
      List Instr)

def swapHalves : List Instr := [movR .t0 lReg, movR lReg rReg, movR rReg .t0]

def roundBody : List Instr := feistel ++ swapHalves

/-- The next round key, 8 bytes on, and the round counted. -/
def roundAdvance : List Instr := [.addi kp kp 8, .addi cnt cnt (-1)]

def passCountAdvance : List Instr := [.addi passes passes (-1)]

/-- A pass: sixteen rounds from the key at `kp` on, which leaves `kp` at
the next pass's first key, then the halves exchanged. -/
def pass : Prog isa :=
  .seq (.block [.li cnt 16])
    (.seq (.loop (.block (roundBody ++ roundAdvance)) (.nonzero cnt))
      (.block (swapHalves ++ passCountAdvance)))

/-- The three passes, from the copy's first key on. -/
def blockBody : Prog isa :=
  .seq (.block [.li passes 3, .addi kp sb keyOff]) (.loop pass (.nonzero passes))

/-- Join R and L, apply FP, and store the block big-endian. -/
def blockStore (dp : Reg) (doff : Nat) : List Instr :=
  ([.shift .sll .d .t0 lReg 32, .logic .xor .t0 .t0 rReg] : List Instr) ++
    permuteCode Spec.TripleDes.fp 64 .t2 .t0 .t3 ++ storeBE 8 .t2 .t1 dp doff

/-- The block at `doff(dp)`, through the three passes in place: encrypted or
decrypted, as the copy of the schedules is laid out. -/
def block (dp : Reg) (doff : Nat) : Prog isa :=
  .seq (.block (blockSave ++ storeConsts roundConsts constOff ++ blockLoad dp doff))
    (.seq blockBody (.block (blockStore dp doff ++ blockRestore)))

end VG.Impl.TripleDes.RISCV64
