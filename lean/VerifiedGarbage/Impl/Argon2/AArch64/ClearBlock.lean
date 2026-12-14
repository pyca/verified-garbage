module

public import VerifiedGarbage.Impl.Argon2.AArch64.Instructions

/-! Clear one 1024-byte block, in a loop of eight passes of sixteen words. The destination in `x0`
is public; neither the old contents nor any input value affects the trace.
-/

@[expose] public section

namespace VG.Impl.Argon2.AArch64.ClearBlock

open VG.AArch64
open VG.Impl.Argon2.AArch64.Instructions

def word (i : Nat) : List Instr := [store .x0 (8 * i) .x8].flatten

def words (n : Nat) : List Instr := (List.range n).flatMap word

/-- The zero in `x8` and the count of passes, eight, in `x9`. -/
def clearSetup : List Instr := [.movz .x .x8 0 0, .movz .x .x9 8 0]

/-- The pointer advanced by a pass's 128 bytes, and the count down by one. -/
def clearAdvance : List Instr := [.addImm .x .x0 .x0 128, .subImm .x .x9 .x9 1]

/-- One pass: sixteen words, then the pointer and the count. -/
def clearBody : Prog isa := .seq (.block (words 16)) (.block clearAdvance)

/-- Eight passes of sixteen words, then the pointer restored. -/
def code : Prog isa :=
  .seq (.block clearSetup)
    (.seq (.loop clearBody (.nonzero .x .x9)) (.block [.subImm .x .x0 .x0 1024]))

end VG.Impl.Argon2.AArch64.ClearBlock
