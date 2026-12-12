module

import VerifiedGarbage.TCB.AArch64.Go.Emit
meta import VerifiedGarbage.TCB.AArch64.Go.Emit

/-!
# Golden tests for the AArch64 Go printer and emitter

What the Go printer prints and refuses (`TCB/AArch64/Go/Print.lean`): every
instruction that names `x28`, Go's `g`, and every write of the stack pointer
but `alloc` and `free`, which it prints as instructions Go's assembler tracks;
and the stubs Go calls the verified functions through
(`TCB/AArch64/Go/Emit.lean`, "Stubs").
-/

namespace VG.Test.AArch64Go

open VG VG.AArch64

/-- An instruction's lines as Go text. -/
def go (i : Instr) : List String := (i.goCode).map AArch64Go.arch.goLine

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

-- A branch on `x28` is refused by the emitter (`Go.Arch.checkLines`), not printed.
#guard (AArch64Go.arch.checkLines "f" (AArch64Go.printer.branch (.zero .x .x28) "20f")).toBool == false
#guard (AArch64Go.arch.checkLines "f" (AArch64Go.printer.branch (.zero .x .x27) "20f")).toBool

-- A stub: the arguments from Go's argument frame in the AAPCS64 registers, in
-- order (a 32-bit one with `MOVWU`), the stack pointer below the frame pointer
-- Go saved around the call, and the result after the arguments.
#guard AArch64Go.arch.stubAsm "vg_f" "out *[48]byte, n uint32, p []byte"
    [⟨"out", 8, true⟩, ⟨"n", 4, true⟩, ⟨"p_base", 8, true⟩, ⟨"p_len", 8, true⟩, ⟨"p_cap", 8, false⟩]
    true ["avx2", "sse4.1"] none =
  "\n// func vgF(out *[48]byte, n uint32, p []byte) (ret uint32)\n\
   // Requires: AVX2, SSE41\n\
   TEXT ·vgF(SB), NOSPLIT, $16-44\n\
   \tMOVD out+0(FP), R0\n\
   \tMOVWU n+8(FP), R1\n\
   \tMOVD p_base+16(FP), R2\n\
   \tMOVD p_len+24(FP), R3\n\
   \tSUB $16, RSP\n\
   \tBL vg_f<>(SB)\n\
   \tADD $16, RSP\n\
   \tMOVW R0, ret+40(FP)\n\
   \tRET\n"

-- A function with no result: no result in the frame, whose size is the end of
-- the last argument, unaligned, as `go vet` computes it.
#guard AArch64Go.arch.stubAsm "vg_g" "a *[66]byte, n uint32" [⟨"a", 8, true⟩, ⟨"n", 4, true⟩]
    false [] none =
  "\n// func vgG(a *[66]byte, n uint32)\n\
   TEXT ·vgG(SB), NOSPLIT, $16-12\n\
   \tMOVD a+0(FP), R0\n\
   \tMOVWU n+8(FP), R1\n\
   \tSUB $16, RSP\n\
   \tBL vg_g<>(SB)\n\
   \tADD $16, RSP\n\
   \tRET\n"

end VG.Test.AArch64Go
