// The functions of `src/internal/vg_p384_rise8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_rise8_ifma:
	vmovdqu64 zmm16, ZMMWORD PTR [r8]
	vpbroadcastq zmm17, QWORD PTR [r10+304]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm0
	vpaddq zmm0, zmm17, zmm0
	vmovdqu64 ZMMWORD PTR [r8], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+64]
	vpbroadcastq zmm17, QWORD PTR [r10+312]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm1
	vpaddq zmm1, zmm17, zmm1
	vmovdqu64 ZMMWORD PTR [r8+64], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+128]
	vpbroadcastq zmm17, QWORD PTR [r10+320]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm2
	vpaddq zmm2, zmm17, zmm2
	vmovdqu64 ZMMWORD PTR [r8+128], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+192]
	vpbroadcastq zmm17, QWORD PTR [r10+328]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm3
	vpaddq zmm3, zmm17, zmm3
	vmovdqu64 ZMMWORD PTR [r8+192], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+256]
	vpbroadcastq zmm17, QWORD PTR [r10+336]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm4
	vpaddq zmm4, zmm17, zmm4
	vmovdqu64 ZMMWORD PTR [r8+256], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+320]
	vpbroadcastq zmm17, QWORD PTR [r10+344]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm5
	vpaddq zmm5, zmm17, zmm5
	vmovdqu64 ZMMWORD PTR [r8+320], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+384]
	vpbroadcastq zmm17, QWORD PTR [r10+352]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm6
	vpaddq zmm6, zmm17, zmm6
	vmovdqu64 ZMMWORD PTR [r8+384], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [r8+448]
	vpbroadcastq zmm17, QWORD PTR [r10+360]
	vpsubq zmm17, zmm17, zmm16
	vpaddq zmm16, zmm16, zmm7
	vpaddq zmm7, zmm17, zmm7
	vmovdqu64 ZMMWORD PTR [r8+448], zmm16
	vmovdqu64 zmm8, ZMMWORD PTR [rcx]
	vmovdqu64 zmm9, ZMMWORD PTR [rcx+64]
	vmovdqu64 zmm10, ZMMWORD PTR [rcx+128]
	vmovdqu64 zmm11, ZMMWORD PTR [rcx+192]
	vmovdqu64 zmm12, ZMMWORD PTR [rcx+256]
	vmovdqu64 zmm13, ZMMWORD PTR [rcx+320]
	vmovdqu64 zmm14, ZMMWORD PTR [rcx+384]
	vmovdqu64 zmm15, ZMMWORD PTR [rcx+448]
	call {vg_p384_mul8_ifma}
	vmovdqu64 ZMMWORD PTR [rcx], zmm0
	vmovdqu64 ZMMWORD PTR [rcx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rcx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rcx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rcx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rcx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rcx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rcx+448], zmm7
	ret
	.p2align 6
