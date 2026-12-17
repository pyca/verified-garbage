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
#guard go (.alloc 64) = ["SUB $64, RSP", "WORD $0xf94003ff\t// ldr xzr, [sp]"]
#guard go (.free 64) = ["ADD $64, RSP"]
-- A frame of more than a page: a `SUB` and a probe for each of its steps, and an
-- `ADD` of its pages and one of the rest, each one instruction.
#guard go (.alloc 4112) = ["SUB $16, RSP", "WORD $0xf94003ff\t// ldr xzr, [sp]",
  "SUB $4096, RSP", "WORD $0xf94003ff\t// ldr xzr, [sp]"]
#guard go (.free 4112) = ["ADD $4096, RSP", "ADD $16, RSP"]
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
#guard (AArch64Go.printer.unencodable (.allocDyn .x0 .x9 65536)).isSome
#guard (AArch64Go.printer.unencodable (.freeDyn .x9)).isSome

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

-- A function with arguments after the eighth: loaded into `R9`, … before the
-- stack pointer moves (the assembler's offsets of `FP` do not follow it), then
-- stored at the new stack pointer, which moves down 8 bytes more than they
-- take, rounded up to 16, so that they end below the saved frame pointer.
#guard AArch64Go.arch.stubAsm "vg_s"
    "a uint64, b uint64, c uint64, d uint64, e uint64, f uint64, g2 uint64, h uint64, i uint32, j uint64"
    ([⟨"a", 8, true⟩, ⟨"b", 8, true⟩, ⟨"c", 8, true⟩, ⟨"d", 8, true⟩, ⟨"e", 8, true⟩,
      ⟨"f", 8, true⟩, ⟨"g2", 8, true⟩, ⟨"h", 8, true⟩, ⟨"i", 4, true⟩, ⟨"j", 8, true⟩]) false [] none =
  "\n// func vgS(a uint64, b uint64, c uint64, d uint64, e uint64, f uint64, g2 uint64, h uint64, i uint32, j uint64)\n\
   TEXT ·vgS(SB), NOSPLIT, $16-80\n\
   \tMOVD a+0(FP), R0\n\
   \tMOVD b+8(FP), R1\n\
   \tMOVD c+16(FP), R2\n\
   \tMOVD d+24(FP), R3\n\
   \tMOVD e+32(FP), R4\n\
   \tMOVD f+40(FP), R5\n\
   \tMOVD g2+48(FP), R6\n\
   \tMOVD h+56(FP), R7\n\
   \tMOVWU i+64(FP), R9\n\
   \tMOVD j+72(FP), R10\n\
   \tSUB $32, RSP\n\
   \tMOVD R9, 0(RSP)\n\
   \tMOVD R10, 8(RSP)\n\
   \tBL vg_s<>(SB)\n\
   \tADD $32, RSP\n\
   \tRET\n"
-- The stub's stack grows with its stack arguments: 48 bytes with none.
#guard AArch64Go.stubStack 0 = 48 && AArch64Go.stubStack 1 = 48 &&
  AArch64Go.stubStack 2 = 64 && AArch64Go.stubStack 7 = 96

-- No parameter is named `g`, which the assembler reads as the register.
#guard !Go.goIdent "g" && Go.goIdent "g2"

-- An indirect call is Go's `CALL (Rn)`, with the model's word (`blr x16`),
-- so that the assembler and linker see it; but not of `x28`, which is `g`.
#guard go (.blr .x16) = ["CALL (R16)"]
#guard (Instr.goCode (.blr .x16)).map (fun | .code _ b => b | _ => []) = [[0x00, 0x02, 0x3f, 0xd6]]
#guard (AArch64Go.printer.unencodable (.blr .x16)).isNone
#guard (AArch64Go.printer.unencodable (.blr .x28)).isSome

end VG.Test.AArch64Go
