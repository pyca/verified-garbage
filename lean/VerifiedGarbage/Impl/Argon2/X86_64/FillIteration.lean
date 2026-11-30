module

public import VerifiedGarbage.Impl.Argon2.X86_64.FillSlices

/-! Reset the slice coordinate before each filling pass. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.FillIteration

variable [Compressor] [Caller]

open VG.X86_64

def setup : List Instr := [.alu32 .xor .r14 (.reg .r14)]

def code : Prog isa := .seq (.block setup) FillSlices.loop

end VG.Impl.Argon2.X86_64.FillIteration
