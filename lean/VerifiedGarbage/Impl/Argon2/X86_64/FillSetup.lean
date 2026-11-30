module

public import VerifiedGarbage.Impl.Argon2.X86_64.Compress

/-! Convert initialization's byte stride to filling dimensions and reset the public pass. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.FillSetup

open VG.X86_64
open VG.Impl.Argon2.X86_64 (at_)

def dimensions : List Instr :=
  [.mov .r12 (.reg .r13), .shift .shr .r12 10, .shift .shr .r13 12]

def reset : List Instr :=
  [.alu32 .xor .rax (.reg .rax), .store (at_ .rbp 0) .rax, .alu32 .xor .rbx (.reg .rbx), .alu32 .xor .r14 (.reg .r14)]

def code : Prog isa := .seq (.block dimensions) (.block reset)

end VG.Impl.Argon2.X86_64.FillSetup
