module

import VerifiedGarbage.TCB.X86_64.Go.Emit
meta import VerifiedGarbage.TCB.X86_64.Go.Emit

/-!
# Golden tests for the x86-64 Go printer and emitter

What the Go printer writes of the model's instructions
(`TCB/X86_64/Go/Print.lean`), and the stubs Go calls the verified functions
through (`TCB/X86_64/Go/Emit.lean`, "Stubs"; `TCB/Go.lean`): where they load each argument
from, and Intel's sequence around the call, which nothing else checks.
-/

namespace VG.Test.X86_64Go

open VG VG.X86_64 VG.Go

/-- An instruction's lines as Go text. -/
def go (i : Instr) : List String := (X86_64Go.Instr.goCode i).map X86_64Go.arch.goLine

-- A straight-line instruction is the bytes of the model's encoding, which
-- Go's assembler copies, with its text as a comment.
#guard go (.mov .rax (.reg .rbx)) = ["BYTE $0x48; BYTE $0x89; BYTE $0xd8\t// mov rax, rbx"]
#guard go .lfence = ["BYTE $0x0f; BYTE $0xae; BYTE $0xe8\t// lfence"]
-- The frames, which Go's assembler must see to track the stack pointer.
#guard go (.subRsp 64) = ["ADJSP $64"]
#guard go (.addRsp 64) = ["ADJSP $-64"]
#guard go (.push [.rbx, .r12]) = ["PUSHQ BX", "PUSHQ R12"]
#guard go (.pop .rbx 2) = ["POPQ BX", "POPQ BX"]
-- A call through a register is refused.
#guard (X86_64Go.printer.unencodable (.callr .rax)).isSome
#guard (X86_64Go.printer.unencodable (.mov .rax (.reg .rbx))).isNone

-- A stub that runs `vg_mcdt_enter`: MXCSR saved before anything, the
-- arguments from Go's argument frame in the System V registers, in order (a
-- 32-bit one with `MOVL`), `LFENCE` before the saved MXCSR is loaded again,
-- and the result after the arguments.
#guard X86_64Go.arch.stubAsm "vg_f" [⟨"out", "*[48]byte", 8⟩, ⟨"n", "uint32", 4⟩, ⟨"p", "*byte", 8⟩]
    (some "vg_mcdt_enter") =
  "\n// func vgF(out *[48]byte, n uint32, p *byte) (ret uint32, ok bool)\n\
   TEXT ·vgF(SB), NOSPLIT, $8-29\n\
   \tSTMXCSR 0(SP)\n\
   \tCALL vg_mcdt_enter<>(SB)\n\
   \tCMPL AX, $1\n\
   \tJNE mode_failed\n\
   \tMOVQ out+0(FP), DI\n\
   \tMOVL n+8(FP), SI\n\
   \tMOVQ p+16(FP), DX\n\
   \tCALL vg_f<>(SB)\n\
   \tLFENCE\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVL AX, ret+24(FP)\n\
   \tMOVB $1, ok+28(FP)\n\
   \tRET\n\
   mode_failed:\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVL $0, ret+24(FP)\n\
   \tMOVB $0, ok+28(FP)\n\
   \tRET\n"

-- One that does not still saves MXCSR, and restores it after `LFENCE`: the
-- function's own code may have changed its status flags.
#guard X86_64Go.arch.stubAsm "vg_g" [⟨"a", "*[66]byte", 8⟩] none =
  "\n// func vgG(a *[66]byte) (ret uint32, ok bool)\n\
   TEXT ·vgG(SB), NOSPLIT, $8-13\n\
   \tSTMXCSR 0(SP)\n\
   \tMOVQ a+0(FP), DI\n\
   \tCALL vg_g<>(SB)\n\
   \tLFENCE\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVL AX, ret+8(FP)\n\
   \tMOVB $1, ok+12(FP)\n\
   \tRET\n"

end VG.Test.X86_64Go
