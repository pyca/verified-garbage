// The functions of `src/internal/vg_p384_chord8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_chord8_ifma:
	vmovdqu64 zmm0, ZMMWORD PTR [rdx]
	vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
	vmovdqu64 zmm4, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm5, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm6, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm7, ZMMWORD PTR [rdx+448]
	vmovdqu64 zmm8, ZMMWORD PTR [rbx]
	vmovdqu64 zmm9, ZMMWORD PTR [rbx+64]
	vmovdqu64 zmm10, ZMMWORD PTR [rbx+128]
	vmovdqu64 zmm11, ZMMWORD PTR [rbx+192]
	vmovdqu64 zmm12, ZMMWORD PTR [rbx+256]
	vmovdqu64 zmm13, ZMMWORD PTR [rbx+320]
	vmovdqu64 zmm14, ZMMWORD PTR [rbx+384]
	vmovdqu64 zmm15, ZMMWORD PTR [rbx+448]
	call {vg_p384_mul8_ifma}
	vmovdqu64 ZMMWORD PTR [rdx], zmm0
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm1
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm2
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm3
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm4
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm6
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm7
	vmovdqu64 zmm0, ZMMWORD PTR [r8]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	call {vg_p384_sqr8_ifma}
	vmovdqu64 zmm16, ZMMWORD PTR [rcx]
	vpsubq zmm17, zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rcx], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+304]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm8, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+64]
	vpsubq zmm17, zmm1, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+64], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+312]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm9, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+128]
	vpsubq zmm17, zmm2, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+128], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+320]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm10, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+192]
	vpsubq zmm17, zmm3, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+192], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+328]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm11, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+256]
	vpsubq zmm17, zmm4, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+256], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+336]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm12, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+320]
	vpsubq zmm17, zmm5, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+320], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+344]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm13, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+384]
	vpsubq zmm17, zmm6, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+384], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+352]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm14, zmm17, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rcx+448]
	vpsubq zmm17, zmm7, zmm16
	vmovdqu64 ZMMWORD PTR [rcx+448], zmm17
	vpsllq zmm17, zmm17, 1
	vpbroadcastq zmm18, QWORD PTR [r10+360]
	vpsubq zmm18, zmm18, zmm16
	vpaddq zmm15, zmm17, zmm18
	vmovdqu64 zmm0, ZMMWORD PTR [r8]
	vmovdqu64 zmm1, ZMMWORD PTR [r8+64]
	vmovdqu64 zmm2, ZMMWORD PTR [r8+128]
	vmovdqu64 zmm3, ZMMWORD PTR [r8+192]
	vmovdqu64 zmm4, ZMMWORD PTR [r8+256]
	vmovdqu64 zmm5, ZMMWORD PTR [r8+320]
	vmovdqu64 zmm6, ZMMWORD PTR [r8+384]
	vmovdqu64 zmm7, ZMMWORD PTR [r8+448]
	call {vg_p384_mul8_ifma}
	vmovdqu64 zmm16, ZMMWORD PTR [rdx]
	vpaddq zmm16, zmm16, zmm0
	vmovdqu64 ZMMWORD PTR [rdx], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+64]
	vpaddq zmm16, zmm16, zmm1
	vmovdqu64 ZMMWORD PTR [rdx+64], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+128]
	vpaddq zmm16, zmm16, zmm2
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+192]
	vpaddq zmm16, zmm16, zmm3
	vmovdqu64 ZMMWORD PTR [rdx+192], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+256]
	vpaddq zmm16, zmm16, zmm4
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+320]
	vpaddq zmm16, zmm16, zmm5
	vmovdqu64 ZMMWORD PTR [rdx+320], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+384]
	vpaddq zmm16, zmm16, zmm6
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdx+448]
	vpaddq zmm16, zmm16, zmm7
	vmovdqu64 ZMMWORD PTR [rdx+448], zmm16
	ret
	.p2align 6
