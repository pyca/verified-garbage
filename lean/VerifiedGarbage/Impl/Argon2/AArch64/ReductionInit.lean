module

public import VerifiedGarbage.Impl.Argon2.AArch64.ClearBlock

/-! Begin the final reduction at lane zero with a zero accumulator in matrix block zero.
The accumulator is cleared sixteen words per pass of a loop counted down in
`x9`, advancing `x0`, which is restored at the end. -/

@[expose] public section

namespace VG.Impl.Argon2.AArch64.ReductionInit

open VG.AArch64
open VG.Impl.Argon2.AArch64.Instructions

def setup : List Instr := [load .x0 .x19 232, imm .x24 0].flatten

/-- The accumulator cleared, as an address-generation block is (`ClearBlock.code`). -/
def clear : Prog isa := ClearBlock.code

def code : Prog isa := .seq (.block setup) clear

end VG.Impl.Argon2.AArch64.ReductionInit
