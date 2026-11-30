module

public import VerifiedGarbage.Impl.Argon2.X86_64.HPrime
public import VerifiedGarbage.Impl.Argon2.X86_64.Compress

/-! Final H′: matrix block zero is the input, using the derivation's hash backend. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.FinalOutput

open VG.X86_64
open VG.Impl.Argon2.X86_64 (at_)

variable [Caller]

def args : List Instr :=
  [.mov .rdi (.mem (at_ .rbp 232)), .mov .rsi (.imm 1024),
    .mov .rdx (.mem (at_ .rbp 256)), .mov .rcx (.mem (at_ .rbp 264)),
    .mov .r8 (.mem (at_ .rbp 248))]

def code (name : String) (h : HPrime.Hash) : Prog isa :=
  .seq (.block args) (Caller.call 1 name (@HPrime.code .direct h))

end VG.Impl.Argon2.X86_64.FinalOutput
