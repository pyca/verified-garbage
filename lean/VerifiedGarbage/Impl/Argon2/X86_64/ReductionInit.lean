module

public import VerifiedGarbage.Impl.Argon2.X86_64.ClearBlock

/-! Begin the final reduction at lane zero with a zero accumulator in matrix block zero. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.ReductionInit

open VG.X86_64
open VG.Impl.Argon2.X86_64 (at_)

def setup : List Instr := [.mov .rdi (.mem (at_ .rbp 232)), .alu32 .xor .rbx (.reg .rbx)]

def code : Prog isa := .seq (.block setup) ClearBlock.code

end VG.Impl.Argon2.X86_64.ReductionInit
