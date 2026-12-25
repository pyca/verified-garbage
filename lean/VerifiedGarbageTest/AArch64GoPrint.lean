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
#guard go (.fmovDX .v16 .x13) = ["FMOVD R13, F16"]
#guard go (.fmovXD .x24 .v16) = ["FMOVD F16, R24"]
#guard go (.vop (.shift .ushr .s4 .v2 .v2 31)) = ["VUSHR $31, V2.S4, V2.S4"]
#guard go (.vop (.tblN false 2 .v16 .v31 .v3)) = ["VTBL V3.B16, [V31.B16, V0.B16], V16.B16"]
#guard go (.vop (.bcax .v0 .v1 .v2 .v3)) = ["VBCAX V3.B16, V2.B16, V1.B16, V0.B16"]
#guard go (.vop (.sha256h .v0 .v1 .v2)) = ["SHA256H V2.S4, V1, V0"]
#guard go (.barrier .dsbSy) = ["DSB $15"]
#guard [Cond.eq, .ne, .hs, .lo, .mi, .pl, .hi, .ls, .ge, .lt, .gt, .le].map (fun c => (AArch64Go.printer.branch c "2b").map AArch64Go.arch.goLine) =
  [["BEQ L2"], ["BNE L2"], ["BHS L2"], ["BLO L2"], ["BMI L2"], ["BPL L2"],
    ["BHI L2"], ["BLS L2"], ["BGE L2"], ["BLT L2"], ["BGT L2"], ["BLE L2"]]
#guard [Cond.bitClear .x3 0, .bitSet .x1 63].map (fun c => (AArch64Go.printer.branch c "2b").map AArch64Go.arch.goLine) =
  [["TBZ $0, R3, L2"], ["TBNZ $63, R1, L2"]]
-- `cmp` and `tst` have their operands in the opposite order too, and a `mov`
-- and a halfword or unscaled load are `MOV`s.
#guard go (.cmp .x0 .x3) = ["CMP R3, R0"]
#guard go (.cmpImm .x2 32) = ["CMP $32, R2"]
#guard go (.subsImm .x9 .x8 1) = ["SUBS $1, R8, R9"]
#guard go (.tstImm .x9 1 61 0) = ["TST $8, R9"]
#guard go (.mov .x0 .x1) = ["MOVD R1, R0"]
#guard go (.movZr .x3) = ["MOVD ZR, R3"]
#guard go (.eorImm .x1 .x2 1 0 7) = ["EOR $255, R2, R1"]
#guard go (.cmnImm .x2 32) = ["CMN $32, R2"]
#guard go (.cset .x3 .hi) = ["CSET HI, R3"]
#guard go (.ldrsh .x1 .x2 6) = ["MOVH 6(R2), R1"]
#guard go (.ldrshR .x1 .x2 .x3) = ["MOVH (R2)(R3<<1), R1"]
#guard go (.ldpPost .x1 .x2 .x3 16) = ["LDP.P 16(R3), (R1, R2)"]
#guard go (.ldpSp .x1 .x2 8) = ["LDP 8(RSP), (R1, R2)"]
#guard go (.cselz .x1 .x2 .mi) = ["CSEL MI, R2, ZR, R1"]
#guard go (.strbSp .x3 9) = ["MOVB R3, 9(RSP)"]
#guard go (.ld1Post .v1 .x2) = ["VLD1.P 16(R2), [V1.B16]"]
#guard go (.umovH .x3 .v4 5) = ["VMOV V4.H[5], R3"]
#guard go (.vop (.uaddw true .v1 .v2 .v3)) = ["VUADDW2 V3.B16, V2.H8, V1.H8"]
#guard go (.vop (.uminB .v1 .v2 .v3)) = ["VUMIN V3.B16, V2.B16, V1.B16"]
#guard go (.subsShift .lsr .w .x1 .x2 .x3 4) = ["SUBSW R3>>4, R2, R1"]
#guard go (.addZr .x1 .x2) = ["ADD ZR, R2, R1"]
#guard go (.subZr .x1 .x2) = ["SUB ZR, R2, R1"]
#guard go (.cselZr .x16 .x0 .eq) = ["CSEL EQ, ZR, R0, R16"]
#guard go (.csinc .w .x16 .x5 .x0 .eq) = ["CSINCW EQ, R5, R0, R16"]
#guard go (.ldrbSp .x3 9) = ["MOVBU 9(RSP), R3"]
#guard go (.strPost .x .x1 .x2 8) = ["MOVD.P R1, 8(R2)"]
#guard go (.strPost .w .x1 .x2 8) = ["MOVW.P R1, 8(R2)"]
#guard go (.strPost .h .x1 .x2 8) = ["MOVH.P R1, 8(R2)"]
#guard go (.strPost .b .x1 .x2 8) = ["MOVB.P R1, 8(R2)"]
#guard go (.ldrdPost .v1 .x2 8) = ["FMOVD.P 8(R2), F1"]
#guard go (.ldrdR .v1 .x2 .x3 true) = ["FMOVD (R2)(R3<<3), F1"]
#guard go (.strdR .v1 .x2 .x3 false) = ["FMOVD F1, (R2)(R3)"]
#guard go (.ld1 .v1 .x2) = ["VLD1 (R2), [V1.B16]"]
#guard go (.ld1PostR .v1 .x2 .x3) = ["VLD1.P (R2)(R3), [V1.B16]"]
#guard go (.ld1x4 .v1 .x2) = ["VLD1 (R2), [V1.B16, V2.B16, V3.B16, V4.B16]"]
#guard go (.ld1x4Post .v1 .x2) = ["VLD1.P 64(R2), [V1.B16, V2.B16, V3.B16, V4.B16]"]
#guard go (.st1 .v1 .x2) = ["VST1 [V1.B16], (R2)"]
#guard go (.st1Post .v1 .x2) = ["VST1.P [V1.B16], 16(R2)"]
#guard go (.st1PostR .v1 .x2 .x3) = ["VST1.P [V1.B16], (R2)(R3)"]
#guard go (.st1x4 .v1 .x2) = ["VST1 [V1.B16, V2.B16, V3.B16, V4.B16], (R2)"]
#guard go (.st1x4Post .v1 .x2) = ["VST1.P [V1.B16, V2.B16, V3.B16, V4.B16], 64(R2)"]
#guard go (.umovB .x3 .v4 5) = ["VMOV V4.B[5], R3"]
#guard go (.fmovSW .v1 .x2) = ["FMOVS R2, F1"]
#guard go (.fmovWS .x1 .v2) = ["FMOVS F2, R1"]
#guard go (.vop (.addv8 .v0 .v1)) = ["VADDV V1.B8, V0"]
#guard go (.vop (.uaddlv8 .v0 .v1)) = ["VUADDLV V1.B8, V0"]
#guard go (.vop (.cnt8 .v0 .v1)) = ["VCNT V1.B8, V0.B8"]
#guard go (.vop (.addpB .v1 .v2 .v3)) = ["VADDP V3.B16, V2.B16, V1.B16"]
#guard go (.vop (.cmtstB .v1 .v2 .v3)) = ["VCMTST V3.B16, V2.B16, V1.B16"]
#guard go (.vop (.ushl .h8 .v1 .v2 .v3)) = ["VUSHL V3.H8, V2.H8, V1.H8"]
#guard go (.movBitmask .x16 1 59 0) = ["ORR $32, ZR, R16"]
#guard go (.ldrh .x12 .x11 16) = ["MOVHU 16(R11), R12"]
#guard go (.strh .x12 .x0 16) = ["MOVH R12, 16(R0)"]
#guard go (.ldurh .x10 .x15 1) = ["MOVHU 1(R15), R10"]
#guard go (.ldurq .v0 .x5 (-16)) = ["FMOVQ -16(R5), F0"]
-- Where the scaled load has the offset too, Go's assembler would take it.
#guard go (.ldurh .x10 .x15 2) = ["WORD $0x784021ea\t// ldurh w10, [x15, #2]"]
#guard go (.ldurq .v0 .x5 16) = ["WORD $0x3cc100a0\t// ldur q0, [x5, #16]"]
#guard go (.stur .w .x1 .x2 (-4)) = ["MOVW R1, -4(R2)"]
#guard go (.stur .w .x1 .x2 4) = ["WORD $0xb8004041\t// stur w1, [x2, #4]"]
#guard go (.ldur .b .x1 .x2 (-1)) = ["MOVBU -1(R2), R1"]
#guard go (.sturq .v3 .x2 (-1)) = ["FMOVQ F3, -1(R2)"]
-- An offset in a register, shifted or not, but not a byte's `lsl #0`; and post-index.
#guard go (.ldrR .w .x1 .x2 .x3 true) = ["MOVWU (R2)(R3<<2), R1"]
#guard go (.strR .h .x1 .x2 .x3 false) = ["MOVH R1, (R2)(R3)"]
#guard go (.ldrR .b .x1 .x2 .x3 true) = ["WORD $0x38637841\t// ldrb w1, [x2, x3, lsl #0]"]
#guard go (.ldrPost .x .x1 .x2 8) = ["MOVD.P 8(R2), R1"]
#guard go (.ldpqPost .v1 .v2 .x3 32) = ["FLDPQ.P 32(R3), (F1, F2)"]
#guard go (.stpqPost .v1 .v2 .x3 32) = ["FSTPQ.P (F1, F2), 32(R3)"]
#guard go (.ldrd .v1 .x2 8) = ["FMOVD 8(R2), F1"]
-- Shifted operands, bitfields and 32-bit forms.
#guard go (.addShift .lsl .x .x0 .x1 .x2 3) = ["ADD R2<<3, R1, R0"]
#guard go (.subShift .lsr .x .x0 .x1 .x2 2) = ["SUB R2>>2, R1, R0"]
#guard go (.neg .x0 .x1) = ["NEG R1, R0"]
#guard go (.neg32 .x0 .x1) = ["NEGW R1, R0"]
#guard go (.orrImm32 .x1 .x2 0 7) = ["ORRW $255, R2, R1"]
#guard go (.eorImm32 .x1 .x2 0 7) = ["EORW $255, R2, R1"]
#guard go (.ldrSp32 .x3 8) = ["MOVWU 8(RSP), R3"]
#guard go (.strSp32 .x3 8) = ["MOVW R3, 8(RSP)"]
#guard go (.cmpShift .lsr .w .x1 .x2 3) = ["CMPW R2>>3, R1"]
#guard go (.subsImm12 .x .x0 .x1 16) = ["SUBS $(16<<12), R1, R0"]
#guard go (.ccmpR .w .x1 .x2 4 .ne) = ["CCMPW NE, R1, R2, $4"]
#guard go (.shiftv .lsr .w .x0 .x1 .x2) = ["LSRW R2, R1, R0"]
#guard go (.asr .x .x0 .x1 3) = ["ASR $3, R1, R0"]
#guard go (.ubfx .x0 .x1 8 16) = ["UBFX $8, R1, $16, R0"]
#guard go (.bfxil .x0 .x1 8 16) = ["BFXIL $8, R1, $16, R0"]
#guard go (.mov32 .x0 .x1) = ["MOVWU R1, R0"]
#guard go (.vop (.tbl8 .v1 .v2 .v3)) = ["VTBL V3.B8, [V2.B16], V1.B8"]
-- Go 1.27's vector forms of `umlal`, `smull`, `smlal`, `mul`, `mls` and `cmhs` are Go's.
#guard go (.vop (.umlal true .v19 .v16 .v17)) = ["VUMLAL2 V17.S4, V16.S4, V19.D2"]
#guard go (.vop (.smull false .v18 .v16 .v17)) = ["VSMULL V17.S2, V16.S2, V18.D2"]
#guard go (.vop (.smlal true .v19 .v16 .v17)) = ["VSMLAL2 V17.S4, V16.S4, V19.D2"]
#guard go (.vop (.smlalH true .v19 .v16 .v17)) = ["VSMLAL2 V17.H8, V16.H8, V19.S4"]
#guard go (.vop (.mulH .mls .v5 .v4 .v0)) = ["VMLS V0.H8, V4.H8, V5.H8"]
#guard go (.vop (.cmp .hs .s4 .v1 .v2 .v3)) = ["VCMHS V3.S4, V2.S4, V1.S4"]
-- What Go 1.27's assembler does not have is its word, with its text: an
-- instruction by element but `dup` and `mov`, `sqdmulh`, `movi`.
#guard go (.vop (.mulHE .mls .v5 .v4 .v0 0)) = ["WORD $0x6f404085\t// mls v5.8h, v4.8h, v0.h[0]"]
#guard go (.vop (.dupE .s4 .v2 .v1 0)) = ["VDUP V1.S[0], V2.S4"]
#guard go (.vop (.sqdmulh .v4 .v7 .v19)) = ["WORD $0x4eb3b4e4\t// sqdmulh v4.4s, v7.4s, v19.4s"]
#guard go (.vop (.mulHE .mul .v5 .v24 .v0 2)) = ["WORD $0x4f608305\t// mul v5.8h, v24.8h, v0.h[2]"]
#guard go (.vop (.smullE .v2 .v26 .v0 1)) = ["WORD $0x0fa0a342\t// smull v2.2d, v26.2s, v0.s[1]"]
#guard go (.vop (.shift .ssra .d2 .v4 .v2 30)) = ["WORD $0x4f621444\t// ssra v4.2d, v2.2d, #30"]
#guard go (.csinv .x .x4 .x20 .x19 .ge) = ["CSINV GE, R20, R19, R4"]
#guard go (.vop (.movi0 .v19)) = ["WORD $0x6f00e413\t// movi v19.2d, #0"]
-- Go's assembler refuses a zero immediate of `MOVZ`, `MOVN` and `MOVK`, and
-- a pair of one register twice.
#guard go (.movz .x .x9 0 0) = ["WORD $0xd2800009\t// movz x9, #0, lsl #0"]
#guard (go (.ldp .x1 .x1 .x0 16)).all (·.startsWith "WORD ")
-- Without the AAPCS64 printer's probe, which a goroutine's stack has no use for.
#guard go (.alloc 64) = ["SUB $64, RSP"]
#guard go (.free 64) = ["ADD $64, RSP"]
-- A frame of more than a page: a `SUB` for each of its steps, and an
-- `ADD` of its pages and one of the rest, each one instruction.
#guard go (.alloc 4112) = ["SUB $16, RSP", "SUB $4096, RSP"]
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
   TEXT ·vgF(SB), $16-44\n\
   \tMOVD out+0(FP), R0\n\
   \tMOVWU n+8(FP), R1\n\
   \tMOVD p_base+16(FP), R2\n\
   \tMOVD p_len+24(FP), R3\n\
   \tSUB $16, RSP\n\
   \tMOVD R30, 0(RSP)\n\
   \tBL vg_f<>(SB)\n\
   \tADD $16, RSP\n\
   \tMOVW R0, ret+40(FP)\n\
   \tRET\n"

-- A function with no result: no result in the frame, whose size is the end of
-- the last argument, unaligned, as `go vet` computes it.
#guard AArch64Go.arch.stubAsm "vg_g" "a *[66]byte, n uint32" [⟨"a", 8, true⟩, ⟨"n", 4, true⟩]
    false [] none =
  "\n// func vgG(a *[66]byte, n uint32)\n\
   TEXT ·vgG(SB), $16-12\n\
   \tMOVD a+0(FP), R0\n\
   \tMOVWU n+8(FP), R1\n\
   \tSUB $16, RSP\n\
   \tMOVD R30, 0(RSP)\n\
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
   TEXT ·vgS(SB), $16-80\n\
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
-- What the stub adds below its frame grows with its stack arguments: 16 bytes with none.
#guard AArch64Go.stubStack 0 = 16 && AArch64Go.stubStack 1 = 16 &&
  AArch64Go.stubStack 2 = 32 && AArch64Go.stubStack 7 = 64

-- No parameter is named `g`, which the assembler reads as the register.
#guard !Go.goIdent "g" && Go.goIdent "g2"

-- An indirect call is Go's `CALL (Rn)`, with the model's word (`blr x16`),
-- so that the assembler and linker see it; but not of `x28`, which is `g`.
#guard go (.blr .x16) = ["CALL (R16)"]
#guard (Instr.goCode (.blr .x16)).map (fun | .code _ b => b | _ => []) = [[0x00, 0x02, 0x3f, 0xd6]]
#guard (AArch64Go.printer.unencodable (.blr .x16)).isNone
#guard (AArch64Go.printer.unencodable (.blr .x28)).isSome

/-! Go's frames (`frame`, `TCB/AArch64/Go/Emit.lean`). The words are those
Go 1.27's assembler writes for `TEXT f<>(SB), NOSPLIT, $0-0` and `$224-0` with a
call in the function (`go tool objdump`). -/

#guard go (.sturFp) = ["MOVD R29, -8(RSP)"]
#guard go (.subSp .x29 8) = ["SUB $8, RSP, R29"]
#guard go (.ldurFp) = ["MOVD -8(RSP), R29"]
-- Those with writeback are two instructions where they are not the `TEXT`'s: the
-- assembler records only a stack pointer moved by `SUB` and `ADD`.
#guard go (.strLrPre 16) = ["SUB $16, RSP", "MOVD R30, 0(RSP)"]
#guard go (.ldrLrPost 240) = ["MOVD 0(RSP), R30", "ADD $240, RSP"]
#guard [Instr.strLrPre 16, .strLrPre 240, .sturFp, .subSp .x29 8, .ldurFp, .ldrLrPost 16, .ldrLrPost 240].map (·.encode) =
  [0xf81f0ffe, 0xf8110ffe, 0xf81f83fd, 0xd10023fd, 0xf85f83fd, 0xf84107fe, 0xf84f07fe].map (some [·])
#guard [Instr.strLrPre 0, .strLrPre 24, .strLrPre 256, .ldrLrPost 256].all (·.encode.isNone)
-- Only Go's printer prints them.
#guard [Instr.strLrPre 16, .sturFp, .ldurFp, .ldrLrPost 16].all fun i =>
  (AArch64Go.printer.unencodable i).isNone && (AArch64.printer.unencodable i).isSome

/-- `b` in a frame of `n` bytes as Go's assembler writes it. -/
def goF (n : Nat) (b : Prog isa) : Prog isa :=
  .frame (.strLrPre n) (.frame .sturFp (.seq (.block [.subSp .x29 8]) b) .ldurFp) (.ldrLrPost n)

/-- The text of the function `vg_f` with the code `c`, or why it is refused. -/
def fn (c : Prog isa) : Except String String :=
  AArch64Go.arch.localFunction <$> AArch64Go.arch.text "vg_f" c (AArch64Go.printer.function c)

def callG : Prog isa := .call "vg_g" (.block [])
def refused (c : Prog isa) : Bool := !(fn c).toBool

-- The frame is the `TEXT`'s, and the lines under it are the body's.
#guard fn (goF 48 (.seq (.block [.strSp .x0 8]) callG)) matches .ok
  "\nTEXT vg_f<>(SB), NOSPLIT, $32-0\n\tMOVD R0, 8(RSP)\n\tBL vg_g<>(SB)\n\tRET\n"
#guard fn (goF 16 callG) matches .ok
  "\nTEXT vg_f<>(SB), NOSPLIT, $0-0\n\tBL vg_g<>(SB)\n\tRET\n"
#guard fn (goF 16 (.icall (.blr .x16) "vg_g" (.block []) (.block []))) matches .ok
  "\nTEXT vg_f<>(SB), NOSPLIT, $0-0\n\tCALL (R16)\n\tRET\n"
-- Any other function has none, so it calls nothing: the assembler would write one.
#guard fn (.block [.strSp .x0 8]) matches .ok "\nTEXT vg_f<>(SB), NOSPLIT, $0-0\n\tMOVD R0, 8(RSP)\n\tRET\n"
#guard refused callG
-- A frame that saves the return address alone is written in the function.
#guard fn (.frame (.strLrPre 32) (.block [.strSp .x0 8]) (.ldrLrPost 32)) matches .ok
  "\nTEXT vg_f<>(SB), NOSPLIT, $0-0\n\tSUB $32, RSP\n\tMOVD R30, 0(RSP)\n\tMOVD R0, 8(RSP)\n\
    \tMOVD 0(RSP), R30\n\tADD $32, RSP\n\tRET\n"
-- Go's assembler writes a different frame for a function that calls nothing;
-- and the instructions that save the frame pointer are refused where they are
-- not the function's.
#guard refused (goF 16 (.block [.movz .x .x0 1 0]))
#guard refused (.seq (.block [.movz .x .x0 1 0]) (goF 16 callG))
#guard refused (.seq (goF 16 callG) (.block [.movz .x .x0 1 0]))
#guard refused (goF 16 (goF 16 callG))
#guard refused (.seq (.frame .sturFp callG .ldurFp) (.block []))

end VG.Test.AArch64Go
