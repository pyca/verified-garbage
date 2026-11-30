module

public import VerifiedGarbage.Impl.Argon2.X86_64.FillLanes

/-! Reset the lane coordinate and fill every lane of one slice. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.FillSlice

variable [Compressor] [Caller]

open VG.X86_64

def setup : List Instr := [.alu32 .xor .rbx (.reg .rbx)]

def code : Prog isa := .seq (.block setup) FillLanes.loop

end VG.Impl.Argon2.X86_64.FillSlice
