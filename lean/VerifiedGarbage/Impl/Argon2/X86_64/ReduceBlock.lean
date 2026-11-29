module

public import VerifiedGarbage.Impl.Argon2.X86_64.FillWrite

/-! XOR a last-lane block at `rsi` into the accumulator at `rdi`. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.ReduceBlock

open VG.X86_64

def code : Prog isa := FillWrite.over (FillWrite.chunk true)

end VG.Impl.Argon2.X86_64.ReduceBlock
