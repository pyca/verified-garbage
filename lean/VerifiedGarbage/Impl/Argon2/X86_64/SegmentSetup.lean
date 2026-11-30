module

public import VerifiedGarbage.Impl.Argon2.X86_64.FillSegment

/-! Reset the address cache per segment and skip the two initialized cells. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.SegmentSetup

variable [Compressor] [Caller]

open VG.X86_64
open VG.Impl.Argon2.X86_64 (at_)

def reset : Prog isa := .seq (.block [.alu32 .xor .rax (.reg .rax)]) (.block AddressCache.save)

def first : List Instr := [
  .mov .rcx (.mem (at_ .rbp 0)), .alu .or .rcx (.reg .r14), .alu .cmp .rcx (.imm 0)]

def index : Prog isa := .seq (.block first)
  (.ite .e (.block [.mov .r15 (.imm 2)]) (.block [.alu32 .xor .r15 (.reg .r15)]))

def check : List Instr := [.alu .cmp .r15 (.reg .r13)]

def prepare : Prog isa := .seq reset index

def code : Prog isa := .seq prepare (.seq (.block check) (.ite .b FillSegment.loop (.block [])))

end VG.Impl.Argon2.X86_64.SegmentSetup
