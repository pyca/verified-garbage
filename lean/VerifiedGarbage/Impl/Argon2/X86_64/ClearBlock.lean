module

public import VerifiedGarbage.Impl.Argon2.X86_64.FillWrite

/-! Clear one 1024-byte address-generation block. The destination in `rdi`
is public; neither the old contents nor any input value affects the trace.
-/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.ClearBlock

open VG.X86_64

def chunk (k : Nat) : List Instr := [.movdquStore (FillWrite.at16 .rdi k) .xmm0]

def code : Prog isa :=
  .seq (.block [.xop (.bin .pxor .xmm0 .xmm0)]) (FillWrite.over chunk)

end VG.Impl.Argon2.X86_64.ClearBlock
