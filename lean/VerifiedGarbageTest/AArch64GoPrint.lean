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

-- A straight-line instruction is Go's instruction: its operands in the
-- opposite order of Arm's, `W` for 32-bit operands, with the model's word,
-- which the emitter does not write.
#guard go (.add .x .x0 .x1 .x2) = ["ADD R2, R1, R0"]
#guard (Instr.goCode (.add .x .x0 .x1 .x2)).map (fun | .code _ b => b | _ => []) =
  [[0x20, 0x00, 0x02, 0x8b]]
#guard go (.subs .w .x3 .x4 .x5) = ["SUBSW R5, R4, R3"]
#guard go (.cselc .x .x16 .x5 .x0 .hs) = ["CSEL HS, R5, R0, R16"]
#guard go (.ccmp .x .x1 0 0 .ne) = ["CCMP NE, R1, $0, $0"]
#guard go (.madd .x .x10 .x14 .x13 .x9) = ["MADD R13, R9, R14, R10"]
#guard go (.logicRor .eor .x .x9 .x9 .x11 14) = ["EOR R11@>14, R9, R9"]
#guard go (.movk .x .x9 1 1) = ["MOVK $(1<<16), R9"]
#guard go (.ldr .w .x10 .x0 8) = ["MOVWU 8(R0), R10"]
#guard go (.str .x .x1 .x2 16) = ["MOVD R1, 16(R2)"]
#guard go (.ldp .x1 .x2 .x0 16) = ["LDP 16(R0), (R1, R2)"]
#guard go (.ldpq .v0 .v1 .x0 32) = ["FLDPQ 32(R0), (F0, F1)"]
#guard go (.umov .x .x16 .v29 0) = ["VMOV V29.D[0], R16"]
#guard go (.vop (.shift .ushr .s4 .v2 .v2 31)) = ["VUSHR $31, V2.S4, V2.S4"]
#guard go (.vop (.tblN false 2 .v16 .v31 .v3)) = ["VTBL V3.B16, [V31.B16, V0.B16], V16.B16"]
#guard go (.vop (.bcax .v0 .v1 .v2 .v3)) = ["VBCAX V3.B16, V2.B16, V1.B16, V0.B16"]
#guard go (.vop (.sha256h .v0 .v1 .v2)) = ["SHA256H V2.S4, V1, V0"]
#guard go (.barrier .dsbSy) = ["DSB $15"]
-- Go 1.27's vector forms of `umlal`, `mul`, `mls` and `cmhs` are Go's.
#guard go (.vop (.umlal true .v19 .v16 .v17)) = ["VUMLAL2 V17.S4, V16.S4, V19.D2"]
#guard go (.vop (.mulH .mls .v5 .v4 .v0)) = ["VMLS V0.H8, V4.H8, V5.H8"]
#guard go (.vop (.cmp .hs .s4 .v1 .v2 .v3)) = ["VCMHS V3.S4, V2.S4, V1.S4"]
-- What Go 1.27's assembler does not have is its word, with its text: an
-- instruction by element but `dup` and `mov`, `sqdmulh`, `movi`.
#guard go (.vop (.mulHE .mls .v5 .v4 .v0 0)) = ["WORD $0x6f404085\t// mls v5.8h, v4.8h, v0.h[0]"]
#guard go (.vop (.dupE .s4 .v2 .v1 0)) = ["VDUP V1.S[0], V2.S4"]
#guard go (.vop (.sqdmulh .v4 .v7 .v19)) = ["WORD $0x4eb3b4e4\t// sqdmulh v4.4s, v7.4s, v19.4s"]
#guard go (.vop (.mulHE .mul .v5 .v24 .v0 2)) = ["WORD $0x4f608305\t// mul v5.8h, v24.8h, v0.h[2]"]
#guard go (.vop (.movi0 .v19)) = ["WORD $0x6f00e413\t// movi v19.2d, #0"]
-- Go's assembler refuses a zero immediate of `MOVZ`, `MOVN` and `MOVK`, and
-- a pair of one register twice.
#guard go (.movz .x .x9 0 0) = ["WORD $0xd2800009\t// movz x9, #0, lsl #0"]
#guard (go (.ldp .x1 .x1 .x0 16)).all (·.startsWith "WORD ")
#guard go (.alloc 64) = ["SUB $64, RSP", "MOVD (RSP), ZR"]
#guard go (.free 64) = ["ADD $64, RSP"]
-- A frame of more than a page: a `SUB` and a probe for each of its steps, and an
-- `ADD` of its pages and one of the rest, each one instruction.
#guard go (.alloc 4112) = ["SUB $16, RSP", "MOVD (RSP), ZR",
  "SUB $4096, RSP", "MOVD (RSP), ZR"]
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
   \tCALL vg_f<>(SB)\n\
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
   \tCALL vg_g<>(SB)\n\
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
   \tCALL vg_s<>(SB)\n\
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

-- The return is Go's `RET`, text with no word of the model's: the one
-- instruction not held to the model's encoding.
#guard AArch64Go.printer.ret = [.text "RET"]

end VG.Test.AArch64Go
