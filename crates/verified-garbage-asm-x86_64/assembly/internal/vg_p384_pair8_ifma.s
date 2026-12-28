// The functions of `src/internal/vg_p384_pair8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_pair8_ifma:
	vmovdqu64 zmm8, ZMMWORD PTR [r8]
	vpbroadcastq zmm9, QWORD PTR [r10+304]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm0
	vpaddq zmm8, zmm8, zmm0
	vmovdqu64 ZMMWORD PTR [r8], zmm9
	vmovdqu64 ZMMWORD PTR [rcx], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+64]
	vpbroadcastq zmm9, QWORD PTR [r10+312]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm1
	vpaddq zmm8, zmm8, zmm1
	vmovdqu64 ZMMWORD PTR [r8+64], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+64], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+128]
	vpbroadcastq zmm9, QWORD PTR [r10+320]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm2
	vpaddq zmm8, zmm8, zmm2
	vmovdqu64 ZMMWORD PTR [r8+128], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+128], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+192]
	vpbroadcastq zmm9, QWORD PTR [r10+328]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm3
	vpaddq zmm8, zmm8, zmm3
	vmovdqu64 ZMMWORD PTR [r8+192], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+192], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+256]
	vpbroadcastq zmm9, QWORD PTR [r10+336]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm4
	vpaddq zmm8, zmm8, zmm4
	vmovdqu64 ZMMWORD PTR [r8+256], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+256], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+320]
	vpbroadcastq zmm9, QWORD PTR [r10+344]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm5
	vpaddq zmm8, zmm8, zmm5
	vmovdqu64 ZMMWORD PTR [r8+320], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+320], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+384]
	vpbroadcastq zmm9, QWORD PTR [r10+352]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm6
	vpaddq zmm8, zmm8, zmm6
	vmovdqu64 ZMMWORD PTR [r8+384], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+384], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [r8+448]
	vpbroadcastq zmm9, QWORD PTR [r10+360]
	vpsubq zmm9, zmm9, zmm8
	vpaddq zmm9, zmm9, zmm7
	vpaddq zmm8, zmm8, zmm7
	vmovdqu64 ZMMWORD PTR [r8+448], zmm9
	vmovdqu64 ZMMWORD PTR [rcx+448], zmm8
	ret
	.p2align 6
