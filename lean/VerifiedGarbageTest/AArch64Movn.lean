module

import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.AArch64.Encode
meta import VerifiedGarbage.TCB.AArch64.Encode
import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide

/-! Golden tests for MOVN (DDI 0487 C6.2 "MOVN"): the complement of the
shifted immediate, the cleared upper half of a 32-bit destination, the
encodable shifts, the printer, the encoding (as `llvm-mc` has it), and the
register the framework says it writes. -/
namespace VG.Test.AArch64Movn
open AArch64

private def initial : State where
  gpr _ := 0x5555555555555555
  v _ := 0
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := []

private def result (i : Instr) (r : Reg) : Option (BitVec 64) := (exec i initial).map (·.gpr r)

#guard result (.movn .x .x1 0 0) .x1 == some 0xffffffffffffffff
#guard result (.movn .x .x1 0x1234 0) .x1 == some 0xffffffffffffedcb
#guard result (.movn .x .x3 0xcdef 2) .x3 == some 0xffff3210ffffffff
#guard result (.movn .x .x30 0xffff 3) .x30 == some 0x0000ffffffffffff
#guard result (.movn .w .x2 5 0) .x2 == some 0x00000000fffffffa
#guard result (.movn .w .x7 0x1234 1) .x7 == some 0x00000000edcbffff
-- Other registers keep their values.
#guard result (.movn .x .x1 0 0) .x2 == some 0x5555555555555555
-- The shift is a multiple of 16 below the size.
#guard (exec (.movn .x .x1 0 4) initial).isNone
#guard (exec (.movn .w .x1 0 2) initial).isNone
-- No memory is accessed, and no CPU feature needed.
#guard addrs (.movn .x .x1 0 0) initial == []
#guard (Instr.movn .x .x1 0 0).requires.isEmpty

#guard Instr.asm (.movn .x .x3 0xcdef 2) == ["movn x3, #52719, lsl #32"]
#guard Instr.asm (.movn .w .x2 5 0) == ["movn w2, #5, lsl #0"]

-- The encodings, as `llvm-mc -triple=aarch64 --show-encoding` gives them.
#guard Instr.encode (.movn .x .x1 0 0) == some [0x92800001]
#guard Instr.encode (.movn .w .x2 5 0) == some [0x128000a2]
#guard Instr.encode (.movn .x .x30 0xffff 3) == some [0x92fffffe]
#guard Instr.encode (.movn .w .x7 0x1234 1) == some [0x12a24687]
#guard Instr.encode (.movn .x .x3 0xcdef 2) == some [0x92d9bde3]
#guard Instr.encode (.movn .x .x1 0 4) == none
#guard Instr.encode (.movn .w .x1 0 2) == none

-- The taint analysis: the result is public.
#guard ((AArch64.Taint.step (AArch64.Taint.ofRegs []) (.movn .x .x1 0 0)).bind
  (AArch64.Taint.step · (.ldr .x .x2 .x1 0))).isSome
#guard (AArch64.Taint.step (AArch64.Taint.ofRegs []) (.ldr .x .x2 .x1 0)).isNone

-- The register the framework says it writes.
#guard [Reg.x1, .x2].map (clobbers (.movn .x .x1 0 0)) == [true, false]

end VG.Test.AArch64Movn
