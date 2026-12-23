module
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxRotate8


/-! Clear the raw-product buffer's high padding. -/

@[expose] public section

namespace VG.Impl.Bignum.X86_64.AdxHeader
open VG.X86_64
open VG.Impl.Bignum.X86_64.AdxRotate8 (at_)

def bases : List Instr :=
  [.mov .r8 (.mem (hdr (sArr Public.aAcc))), .mov .r9 (.mem (hdr sW)),
   .shift .shl .r9 4, .alu .add .r9 (.reg .r8), .alu .add .r9 (.imm 16)]

def clearHigh : List Instr :=
  [.alu32 .xor .rax (.reg .rax), .store (at_ .r9 0) .rax, .store (at_ .r9 8) .rax]

/-- The high pad cleared. -/
def clear : Prog isa := .seq (.block bases) (.block clearHigh)

end VG.Impl.Bignum.X86_64.AdxHeader
