module

import VerifiedGarbage.TCB.AArch64.Go.Emit
meta import VerifiedGarbage.TCB.AArch64.Go.Emit

/-!
# Golden tests for the AArch64 Go printer and emitter

What the Go printer prints and refuses (`TCB/AArch64/Go/Print.lean`): every
instruction that names `x28`, Go's `g`, and every write of the stack pointer
but `alloc` and `free`, which it prints as instructions Go's assembler tracks.
-/

namespace VG.Test.AArch64Go

open VG VG.AArch64

/-- An instruction's lines as Go text. -/
def go (i : Instr) : List String := (i.goCode).map VG.GoEmit.AArch64.goLine

#guard go (.add .x .x0 .x1 .x2) = ["WORD $0x8b020020\t// add x0, x1, x2"]
#guard go (.alloc 64) = ["SUB $64, RSP"]
#guard go (.free 64) = ["ADD $64, RSP"]
#guard go (.align 6) = ["PCALIGN $64"]

-- `x28` in any operand, at either width, is refused; other registers are not.
#guard (Instr.add .x .x28 .x1 .x2).namesG
#guard (Instr.add .x .x0 .x28 .x2).namesG
#guard (Instr.ldr .w .x28 .x0 8).namesG
#guard (Instr.str .x .x1 .x28 8).namesG
#guard !(Instr.add .x .x27 .x1 .x2).namesG
#guard !(Instr.ldr .x .x2 .x0 280).namesG
#guard (AArch64Go.printer.unencodable (.add .x .x28 .x1 .x2)).isSome
#guard (AArch64Go.printer.unencodable (.add .x .x0 .x1 .x2)).isNone

-- Writes of the stack pointer Go's assembler does not track are refused.
#guard (AArch64Go.printer.unencodable (.push .x30)).isSome
#guard (AArch64Go.printer.unencodable (.pushPair .x30 .x19 64)).isSome
#guard (AArch64Go.printer.unencodable (.alloc 64)).isNone

-- A branch on `x28` is refused by the emitter (`checkG`), not printed.
#guard (VG.GoEmit.AArch64.checkG "t" "f" (AArch64Go.printer.branch (.zero .x .x28) "20f")).toBool == false
#guard (VG.GoEmit.AArch64.checkG "t" "f" (AArch64Go.printer.branch (.zero .x .x27) "20f")).toBool

end VG.Test.AArch64Go
