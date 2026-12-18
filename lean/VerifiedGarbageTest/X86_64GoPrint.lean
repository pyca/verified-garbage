module

import VerifiedGarbage.TCB.X86_64.Go.Emit
meta import VerifiedGarbage.TCB.X86_64.Go.Emit
import VerifiedGarbage.Artifacts.Md5.X86_64
meta import VerifiedGarbage.Artifacts.Md5.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV
meta import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV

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

-- A straight-line instruction is Go's instruction: its operands in the
-- opposite order of Intel's, the size a suffix of the mnemonic, with the
-- model's bytes, which the emitter does not write.
#guard go (.mov .rax (.reg .rbx)) = ["MOVQ BX, AX"]
#guard (X86_64Go.Instr.goCode (.mov .rax (.reg .rbx))).map (fun | .code _ b => b | _ => []) =
  [[0x48, 0x89, 0xd8]]
#guard go .lfence = ["LFENCE"]
#guard go (.alu32 .sub .rcx (.imm 7)) = ["SUBL $7, CX"]
#guard go (.store8 { base := .rdi, index := some .rsi, disp := -1 } .rax) = ["MOVB AL, -1(DI)(SI*1)"]
#guard go (.movImm64 .r8 (-1)) = ["MOVQ $-1, R8"]
#guard go (.movzx8 .rax { base := .rsi, disp := 3 }) = ["MOVBLZX 3(SI), AX"]
#guard go (.shiftCl .shl .rdx) = ["SHLQ CX, DX"]
-- `CMP` keeps Intel's order; `TEST` takes its immediate first.
#guard go (.alu .cmp .rax (.reg .rdx)) = ["CMPQ AX, DX"]
#guard go (.alu .test .r14 (.imm 1)) = ["TESTQ $1, R14"]
#guard go (.mulx .rdx .rax (.mem { base := .rsi, disp := 8 })) = ["MULXQ 8(SI), AX, DX"]
#guard go (.cmov .b .rdx (.reg .r11)) = ["CMOVQCS R11, DX"]
#guard go (.shld .rax .rbx 3) = ["SHLQ $3, BX, AX"]
#guard go (.imul3 .rax .rbx 19) = ["IMUL3Q $19, BX, AX"]
-- SSE instructions have Go's names, VEX and EVEX ones Intel's.
#guard go (.xop (.bin .paddd .xmm1 .xmm2)) = ["PADDL X2, X1"]
#guard go (.xop (.bin .pmuludq .xmm1 .xmm2)) = ["PMULULQ X2, X1"]
#guard go (.movdquLoad .xmm3 { base := .rdi, disp := 16 }) = ["MOVOU 16(DI), X3"]
#guard go (.vop (.vbin .vpsubw .l256 .xmm1 .xmm2 .xmm3)) = ["VPSUBW Y3, Y2, Y1"]
#guard go (.vop (.vpblendd .l256 .xmm0 .xmm15 .xmm1 15)) = ["VPBLENDD $15, Y1, Y15, Y0"]
-- An SSE shift's count is a signed byte.
#guard go (.xop (.shift .psrldq .xmm3 255)) = ["PSRLO $-1, X3"]
-- AVX-512: the opmask before the destination, `.Z` to zero, `.BCST` to broadcast.
#guard go (.kLoad .rax .xmm2 { base := .rdi, disp := 40 }) =
  ["KMOVW AX, K1", "VMOVDQU64.Z 40(DI), K1, Z2"]
#guard go (.kStore8 { base := .rbp, index := some .rdi, scale := 2 } .rdx .xmm0) =
  ["KMOVQ DX, K1", "VMOVDQU8 Z0, K1, (BP)(DI*2)"]
#guard go (.zbcst .vpandq .xmm0 .xmm1 { base := .r10, disp := 96 }) = ["VPANDQ.BCST 96(R10), Z1, Z0"]
#guard go (.vpcmpltuw .rax .xmm1 .xmm6) = ["VPCMPUW $1, Z6, Z1, K1", "KMOVD K1, AX"]
#guard go (.eop (.vpternlogq (.hi .xmm25) (.hi .xmm23) (.hi .xmm28) 216)) =
  ["VPTERNLOGQ $216, Y28, Y23, Y25"]
#guard go (.vpblendmq (.lo .xmm0) .k2 (.lo .xmm1) (.lo .xmm2)) = ["VPBLENDMQ Z2, Z1, K2, Z0"]
-- What Go's assembler does not have, or does not take (`K0` as an opmask,
-- `SPB`), is the bytes of the model's encoding, with its text.
#guard go (.vop (.vsha512msg1 .xmm0 .xmm1)) =
  ["BYTE $0xc4; BYTE $0xe2; BYTE $0x7f; BYTE $0xcc; BYTE $0xc1\t// vsha512msg1 ymm0, xmm1"]
#guard (go (.vpblendmq (.lo .xmm0) .k0 (.lo .xmm1) (.lo .xmm2))).all (·.startsWith "BYTE ")
#guard (go (.store8 { base := .rdi } .rsp)).all (·.startsWith "BYTE ")
#guard (X86_64Go.printer.unencodable (.vop (.vsha512msg1 .xmm0 .xmm1))).isNone
-- The frames, which Go's assembler must see to track the stack pointer.
#guard go (.subRsp 64) = ["ADJSP $64",
  "TESTB $0, (SP)"]
#guard go (.addRsp 64) = ["ADJSP $-64"]
-- A frame of more than a page: an `ADJSP` and a probe for each of its steps.
#guard go (.subRsp 4160) = ["ADJSP $64",
  "TESTB $0, (SP)", "ADJSP $4096",
  "TESTB $0, (SP)"]
#guard go (.addRsp 4160) = ["ADJSP $-4160"]
#guard go (.push [.rbx, .r12]) = ["PUSHQ BX", "PUSHQ R12"]
#guard go (.pop .rbx 2) = ["POPQ BX", "POPQ BX"]
-- A call through a register is Go's instruction, not its bytes, so that the
-- assembler and linker see it (`-spectre=ret` makes it a retpoline), with the
-- model's bytes; one through memory, which `-spectre=ret` refuses, is refused.
#guard go (.callr .r11) = ["CALL R11"]
#guard (X86_64Go.Instr.goCode (.callr .r11)).map (fun | .code _ b => b | _ => []) = [[0x41, 0xff, 0xd3]]
#guard (X86_64Go.printer.unencodable (.callr .r11)).isNone
#guard (X86_64Go.printer.unencodable (.callm { base := .rsp, disp := 16 })).isSome
#guard (X86_64Go.printer.unencodable (.mov .rax (.reg .rbx))).isNone
-- Nor does it record how a frame whose size is in a register moves `rsp`.
#guard (X86_64Go.printer.unencodable (.allocDyn .rdi .rax 65536)).isSome
#guard (X86_64Go.printer.unencodable .freeDyn).isSome

-- The stack a function with `n` arguments on the stack may use, with its stub
-- (its frame, the saved frame pointer, the return address and a retpoline
-- thunk's call): 792 bytes in all, Go's linker's limit for a NOSPLIT chain.
#guard X86_64Go.stubStack 0 = 32 && X86_64Go.stubStack 2 = 48

/-- MD5's x86-64 artifact, as one of the Go target. -/
def md5 : Option EmitArtifact :=
  Artifacts.Md5.X86_64.artifacts.head?.map fun a => .of X86_64Go.emitter a.toGoX86_64

/-- Whether `checkStub` refuses MD5's artifact for its stack, on amd64 with
the limit `limit` for a `NOSPLIT` chain: as on every architecture, from the
architecture's `stubStack` and `nosplitLimit` (`Go.Arch.checkStackBudget`). -/
def refusedForStack (limit : Nat) : Bool :=
  match md5 with
  | some a => match ({ X86_64Go.arch with nosplitLimit := limit } : Arch).checkStub a with
    | .error e => (e.splitOn "NOSPLIT").length > 1
    | .ok _ => false
  | none => false

-- `checkStub` lets MD5's function through with its stack and its stub's at
-- the limit, and refuses it one byte under: no architecture can leave the
-- check out (its three arguments are all in registers).
#guard md5.any fun a => !refusedForStack (a.stack + X86_64Go.stubStack 0) &&
  refusedForStack (a.stack + X86_64Go.stubStack 0 - 1)
#guard md5.any fun a => (X86_64Go.arch.checkStub a).toBool

-- A stub that runs `vg_mcdt_enter`: MXCSR saved before anything, the
-- arguments from Go's argument frame in the System V registers, in order (a
-- 32-bit one with `MOVL`), `LFENCE` before the saved MXCSR is loaded again,
-- and the result after the arguments: a slice's pointer and length, not its
-- capacity, which is a word of the frame all the same; before it, the features
-- it requires.
#guard X86_64Go.arch.stubAsm "vg_f" "out *[48]byte, n uint32, p []byte"
    [⟨"out", 8, true⟩, ⟨"n", 4, true⟩, ⟨"p_base", 8, true⟩, ⟨"p_len", 8, true⟩, ⟨"p_cap", 8, false⟩]
    true ["avx2", "sse4.1"]
    (some "vg_mcdt_enter") =
  "\n// func vgF(out *[48]byte, n uint32, p []byte) (ret uint32, ok bool)\n\
   // Requires: AVX2, SSE41\n\
   TEXT ·vgF(SB), NOSPLIT, $8-45\n\
   \tSTMXCSR 0(SP)\n\
   \tCALL vg_mcdt_enter<>(SB)\n\
   \tCMPL AX, $1\n\
   \tJNE mode_failed\n\
   \tMOVQ out+0(FP), DI\n\
   \tMOVL n+8(FP), SI\n\
   \tMOVQ p_base+16(FP), DX\n\
   \tMOVQ p_len+24(FP), CX\n\
   \tCALL vg_f<>(SB)\n\
   \tLFENCE\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVL AX, ret+40(FP)\n\
   \tMOVB $1, ok+44(FP)\n\
   \tRET\n\
   mode_failed:\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVL $0, ret+40(FP)\n\
   \tMOVB $0, ok+44(FP)\n\
   \tRET\n"

-- One that does not still saves MXCSR, and restores it after `LFENCE`: the
-- function's own code may have changed its status flags.
#guard X86_64Go.arch.stubAsm "vg_g" "a *[66]byte" [⟨"a", 8, true⟩] true [] none =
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

-- A function with no result: the stub returns `ok` alone, right after the
-- arguments (aligned to 8), on both of its paths.
#guard X86_64Go.arch.stubAsm "vg_h" "a *[66]byte, n uint32" [⟨"a", 8, true⟩, ⟨"n", 4, true⟩]
    false [] (some "vg_mcdt_enter") =
  "\n// func vgH(a *[66]byte, n uint32) (ok bool)\n\
   TEXT ·vgH(SB), NOSPLIT, $8-17\n\
   \tSTMXCSR 0(SP)\n\
   \tCALL vg_mcdt_enter<>(SB)\n\
   \tCMPL AX, $1\n\
   \tJNE mode_failed\n\
   \tMOVQ a+0(FP), DI\n\
   \tMOVL n+8(FP), SI\n\
   \tCALL vg_h<>(SB)\n\
   \tLFENCE\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVB $1, ok+16(FP)\n\
   \tRET\n\
   mode_failed:\n\
   \tLDMXCSR 0(SP)\n\
   \tMOVB $0, ok+16(FP)\n\
   \tRET\n"

-- A function with arguments after the sixth: each copied by `AX` to its
-- stub's frame, the first at `0(SP)` (a 32-bit one with `MOVL`), where the
-- function finds them above its return address, MXCSR saved above them.
#guard X86_64Go.arch.stubAsm "vg_s" "a uint64, b uint64, c uint64, d uint64, e uint64, f uint64, g2 uint32, h uint64"
    ([⟨"a", 8, true⟩, ⟨"b", 8, true⟩, ⟨"c", 8, true⟩, ⟨"d", 8, true⟩, ⟨"e", 8, true⟩,
      ⟨"f", 8, true⟩, ⟨"g2", 4, true⟩, ⟨"h", 8, true⟩]) true [] none =
  "\n// func vgS(a uint64, b uint64, c uint64, d uint64, e uint64, f uint64, g2 uint32, h uint64) (ret uint32, ok bool)\n\
   TEXT ·vgS(SB), NOSPLIT, $24-69\n\
   \tSTMXCSR 16(SP)\n\
   \tMOVL g2+48(FP), AX\n\
   \tMOVQ AX, 0(SP)\n\
   \tMOVQ h+56(FP), AX\n\
   \tMOVQ AX, 8(SP)\n\
   \tMOVQ a+0(FP), DI\n\
   \tMOVQ b+8(FP), SI\n\
   \tMOVQ c+16(FP), DX\n\
   \tMOVQ d+24(FP), CX\n\
   \tMOVQ e+32(FP), R8\n\
   \tMOVQ f+40(FP), R9\n\
   \tCALL vg_s<>(SB)\n\
   \tLFENCE\n\
   \tLDMXCSR 16(SP)\n\
   \tMOVL AX, ret+64(FP)\n\
   \tMOVB $1, ok+68(FP)\n\
   \tRET\n"

-- Names as Go writes them: initialisms in capitals, and the variable of an
-- implementation's name, one for the package.
#guard Go.goName "vg_ecdh_p384_ifma" = "vgECDHP384IFMA"
#guard Go.goName "vg_ec_p521_public_key_auto" = "vgECP521PublicKeyAuto"
#guard Go.exportedName "vg_ec_p521_public_key_auto" = "ECP521PublicKeyAuto"
#guard X86_64Go.arch.featureVar "sse4.1" = "deps.X86HasSSE41"
#guard Go.exportedName "vg_mlkem768_encaps_auto" = "MLKEM768EncapsAuto"
#guard Go.goName "vg_mldsa65_sign_avx512" = "vgMLDSA65SignAVX512"
#guard Go.goName "vg_mlkem768_encaps_vbmi2" = "vgMLKEM768EncapsVBMI2"

-- Each algorithm's functions are a package of their own: the NIST curves'
-- `nistec`, ML-KEM's `mlkem`; another algorithm has none until it is added.
#guard Go.packageOf "ec_p384_compressed" = some "nistec"
#guard Go.packageOf "ecdh_p521" = some "nistec"
#guard Go.packageOf "ecdsa_p384" = some "nistec"
#guard Go.packageOf "mlkem768" = some "mlkem"
#guard Go.packageOf "mlkem1024" = some "mlkem"
#guard Go.packageOf "mldsa44" = some "mldsa"
#guard Go.packageOf "mcdt" = none
#guard Go.packageOf "sha256" = none
#guard Go.packageDir "mlkem" = "internal/generated/mlkem"

-- A slice is a Go slice, whose length is named as `vet` names it.
#guard (Go.paramOf ("digest", .slice false .u8 "digest_len")).toOption ==
  some ⟨"digest", "[]byte", [⟨"digest_base", 8, true⟩, ⟨"digest_len", 8, true⟩, ⟨"digest_cap", 8, false⟩]⟩
#guard (Go.paramOf ("digest", .slice false .u8 "n")).toOption == none

-- The other encodings of an instruction (`Instr.encodeAlts`), which the check
-- of Go's bytes accepts (`ci/check_go_bytes.py`): each expected list has the
-- bytes Go's assembler writes for the instruction's Go text.
-- A commutative instruction, whose sources the encoder swapped
-- (`vpor ymm0, ymm0, ymm10` as `VPOR Y10, Y0, Y0`): both orders.
#guard Instr.encode (.vop (.vbin .vpor .l256 .xmm0 .xmm0 .xmm10)) = some [[0xc5, 0xad, 0xeb, 0xc0]]
#guard Instr.encodeAlts (.vop (.vbin .vpor .l256 .xmm0 .xmm0 .xmm10)) =
  [[[0xc4, 0xc1, 0x7d, 0xeb, 0xc2]], [[0xc5, 0xad, 0xeb, 0xc0]]]
-- One that is not commutative has none.
#guard Instr.encodeAlts (.vop (.vbin .vpsubd .l256 .xmm0 .xmm0 .xmm10)) = []
-- `vmovdqa xmm4, xmm1` (`VMOVDQA X1, X4`): the load and the store form.
#guard Instr.encode (.vop (.vmovdqa .l128 .xmm4 .xmm1)) = some [[0xc5, 0xf9, 0x6f, 0xe1]]
#guard Instr.encodeAlts (.vop (.vmovdqa .l128 .xmm4 .xmm1)) =
  [[[0xc5, 0xf9, 0x6f, 0xe1]], [[0xc5, 0xf9, 0x7f, 0xcc]]]
-- `vmovdqa64 ymm11, ymm0` (`VMOVDQA64 Y0, Y11`).
#guard Instr.encode (.eop (.vmovdqa64 (.lo .xmm11) (.lo .xmm0))) =
  some [[0x62, 0x71, 0xfd, 0x28, 0x6f, 0xd8]]
#guard Instr.encodeAlts (.eop (.vmovdqa64 (.lo .xmm11) (.lo .xmm0))) =
  [[[0x62, 0x71, 0xfd, 0x28, 0x6f, 0xd8]], [[0x62, 0xd1, 0xfd, 0x28, 0x7f, 0xc3]]]
-- `vmovq xmm1, qword ptr [rdx+14]` (`VMOVQ 14(DX), X1`): `VEX.66.0F.W1 6E`.
#guard Instr.encode (.vmovqLoad .xmm1 ⟨.rdx, none, 1, 14⟩) = some [[0xc5, 0xfa, 0x7e, 0x4a, 0x0e]]
#guard Instr.encodeAlts (.vmovqLoad .xmm1 ⟨.rdx, none, 1, 14⟩) =
  [[[0xc4, 0xe1, 0xf9, 0x6e, 0x4a, 0x0e]]]
-- `vpbroadcastq ymm2, qword ptr [rdx+12]` (`VPBROADCASTQ 12(DX), Y2`): VEX,
-- of `ymm0`–`ymm15` only.
#guard Instr.encode (.evBroadcastLoad (.lo .xmm2) ⟨.rdx, none, 1, 12⟩) =
  some [[0x62, 0xf2, 0xfd, 0x28, 0x59, 0x92, 0x0c, 0x00, 0x00, 0x00]]
#guard Instr.encodeAlts (.evBroadcastLoad (.lo .xmm2) ⟨.rdx, none, 1, 12⟩) =
  [[[0xc4, 0xe2, 0x7d, 0x59, 0x52, 0x0c]]]
#guard Instr.encodeAlts (.evBroadcastLoad (.hi .xmm16) ⟨.rdx, none, 1, 12⟩) = []
-- `mov rax, 1` (`MOVQ $1, AX`): `mov eax, 1`, which zero-extends; not of a
-- negative immediate, which `mov r64, imm` sign-extends.
#guard Instr.encode (.mov .rax (.imm 1)) = some [[0x48, 0xc7, 0xc0, 0x01, 0x00, 0x00, 0x00]]
#guard Instr.encodeAlts (.mov .rax (.imm 1)) = [[[0xb8, 0x01, 0x00, 0x00, 0x00]]]
#guard Instr.encodeAlts (.mov .rax (.imm (-1))) = []
#guard Instr.encodeAlts (.movImm64 .r9 0x80000000) = [[[0x41, 0xb9, 0x00, 0x00, 0x00, 0x80]]]
#guard Instr.encodeAlts (.movImm64 .r9 0x100000000) = []
-- The note of the other encodings (`Go.altsNote`), which the Go printer
-- ends a line it leaves to Go's assembler in; a frame's has none.
#guard altsNote [[0xc4, 0xc1], [0xb8]] = "\t// ~c4c1|b8"
#guard altsNote [] = ""
#guard go (.push [.rbx]) = ["PUSHQ BX"]

end VG.Test.X86_64Go
