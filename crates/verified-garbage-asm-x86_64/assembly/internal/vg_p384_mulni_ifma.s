// The functions of `src/internal/vg_p384_mulni_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mulni_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpmadd52huq ymm31, ymm0, ymm8
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpmadd52huq ymm30, ymm1, ymm8
	vpmadd52huq ymm30, ymm0, ymm9
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpmadd52huq ymm29, ymm2, ymm8
	vpmadd52huq ymm29, ymm1, ymm9
	vpmadd52huq ymm29, ymm0, ymm10
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpmadd52huq ymm28, ymm3, ymm8
	vpmadd52huq ymm28, ymm2, ymm9
	vpmadd52huq ymm28, ymm1, ymm10
	vpmadd52huq ymm28, ymm0, ymm11
	vmovdqu64 ymm27, YMMWORD PTR [r10+128]
	vpmadd52huq ymm27, ymm4, ymm8
	vpmadd52huq ymm27, ymm3, ymm9
	vpmadd52huq ymm27, ymm2, ymm10
	vpmadd52huq ymm27, ymm1, ymm11
	vpmadd52huq ymm27, ymm0, ymm12
	vmovdqu64 ymm26, YMMWORD PTR [r10+160]
	vpmadd52huq ymm26, ymm5, ymm8
	vpmadd52huq ymm26, ymm4, ymm9
	vpmadd52huq ymm26, ymm3, ymm10
	vpmadd52huq ymm26, ymm2, ymm11
	vpmadd52huq ymm26, ymm1, ymm12
	vpmadd52huq ymm26, ymm0, ymm13
	vmovdqu64 ymm25, YMMWORD PTR [r10+192]
	vpmadd52huq ymm25, ymm6, ymm8
	vpmadd52huq ymm25, ymm5, ymm9
	vpmadd52huq ymm25, ymm4, ymm10
	vpmadd52huq ymm25, ymm3, ymm11
	vpmadd52huq ymm25, ymm2, ymm12
	vpmadd52huq ymm25, ymm1, ymm13
	vpmadd52huq ymm25, ymm0, ymm14
	vmovdqu64 ymm24, YMMWORD PTR [r10+224]
	vpmadd52huq ymm24, ymm7, ymm8
	vpmadd52huq ymm24, ymm6, ymm9
	vpmadd52huq ymm24, ymm5, ymm10
	vpmadd52huq ymm24, ymm4, ymm11
	vpmadd52huq ymm24, ymm3, ymm12
	vpmadd52huq ymm24, ymm2, ymm13
	vpmadd52huq ymm24, ymm1, ymm14
	vpmadd52huq ymm24, ymm0, ymm15
	vmovdqu64 ymm23, YMMWORD PTR [r10+256]
	vpmadd52huq ymm23, ymm7, ymm9
	vpmadd52huq ymm23, ymm6, ymm10
	vpmadd52huq ymm23, ymm5, ymm11
	vpmadd52huq ymm23, ymm4, ymm12
	vpmadd52huq ymm23, ymm3, ymm13
	vpmadd52huq ymm23, ymm2, ymm14
	vpmadd52huq ymm23, ymm1, ymm15
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm7, ymm10
	vpmadd52huq ymm22, ymm6, ymm11
	vpmadd52huq ymm22, ymm5, ymm12
	vpmadd52huq ymm22, ymm4, ymm13
	vpmadd52huq ymm22, ymm3, ymm14
	vpmadd52huq ymm22, ymm2, ymm15
	vmovdqu64 ymm21, YMMWORD PTR [r10+288]
	vpsubq ymm22, ymm22, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm7, ymm11
	vpmadd52huq ymm21, ymm6, ymm12
	vpmadd52huq ymm21, ymm5, ymm13
	vpmadd52huq ymm21, ymm4, ymm14
	vpmadd52huq ymm21, ymm3, ymm15
	vmovdqu64 ymm20, YMMWORD PTR [r10+320]
	vpsubq ymm21, ymm21, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm7, ymm12
	vpmadd52huq ymm20, ymm6, ymm13
	vpmadd52huq ymm20, ymm5, ymm14
	vpmadd52huq ymm20, ymm4, ymm15
	vmovdqu64 ymm19, YMMWORD PTR [r10+352]
	vpsubq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm7, ymm13
	vpmadd52huq ymm19, ymm6, ymm14
	vpmadd52huq ymm19, ymm5, ymm15
	vmovdqu64 ymm18, YMMWORD PTR [r10+384]
	vpsubq ymm19, ymm19, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm7, ymm14
	vpmadd52huq ymm18, ymm6, ymm15
	vmovdqu64 ymm17, YMMWORD PTR [r10+416]
	vpsubq ymm18, ymm18, ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm7, ymm15
	vmovdqu64 ymm16, YMMWORD PTR [r10+448]
	vpsubq ymm17, ymm17, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [r10+960]
	vpmadd52luq ymm16, ymm0, ymm8
	vmovdqu64 YMMWORD PTR [rdi+3264], ymm16
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm1, ymm8
	vpmadd52luq ymm16, ymm0, ymm9
	vpsllq ymm31, ymm31, 4
	vpaddq ymm31, ymm16, ymm31
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm2, ymm8
	vpmadd52luq ymm16, ymm1, ymm9
	vpmadd52luq ymm16, ymm0, ymm10
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm16, ymm30
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm3, ymm8
	vpmadd52luq ymm16, ymm2, ymm9
	vpmadd52luq ymm16, ymm1, ymm10
	vpmadd52luq ymm16, ymm0, ymm11
	vpsllq ymm29, ymm29, 4
	vpaddq ymm29, ymm16, ymm29
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm4, ymm8
	vpmadd52luq ymm16, ymm3, ymm9
	vpmadd52luq ymm16, ymm2, ymm10
	vpmadd52luq ymm16, ymm1, ymm11
	vpmadd52luq ymm16, ymm0, ymm12
	vpsllq ymm28, ymm28, 4
	vpaddq ymm28, ymm16, ymm28
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm5, ymm8
	vpmadd52luq ymm16, ymm4, ymm9
	vpmadd52luq ymm16, ymm3, ymm10
	vpmadd52luq ymm16, ymm2, ymm11
	vpmadd52luq ymm16, ymm1, ymm12
	vpmadd52luq ymm16, ymm0, ymm13
	vpsllq ymm27, ymm27, 4
	vpaddq ymm27, ymm16, ymm27
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm6, ymm8
	vpmadd52luq ymm16, ymm5, ymm9
	vpmadd52luq ymm16, ymm4, ymm10
	vpmadd52luq ymm16, ymm3, ymm11
	vpmadd52luq ymm16, ymm2, ymm12
	vpmadd52luq ymm16, ymm1, ymm13
	vpmadd52luq ymm16, ymm0, ymm14
	vpsllq ymm26, ymm26, 4
	vpaddq ymm26, ymm16, ymm26
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm8
	vpmadd52luq ymm16, ymm6, ymm9
	vpmadd52luq ymm16, ymm5, ymm10
	vpmadd52luq ymm16, ymm4, ymm11
	vpmadd52luq ymm16, ymm3, ymm12
	vpmadd52luq ymm16, ymm2, ymm13
	vpmadd52luq ymm16, ymm1, ymm14
	vpmadd52luq ymm16, ymm0, ymm15
	vpsllq ymm25, ymm25, 4
	vpaddq ymm25, ymm16, ymm25
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm9
	vpmadd52luq ymm16, ymm6, ymm10
	vpmadd52luq ymm16, ymm5, ymm11
	vpmadd52luq ymm16, ymm4, ymm12
	vpmadd52luq ymm16, ymm3, ymm13
	vpmadd52luq ymm16, ymm2, ymm14
	vpmadd52luq ymm16, ymm1, ymm15
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm16, ymm24
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm10
	vpmadd52luq ymm16, ymm6, ymm11
	vpmadd52luq ymm16, ymm5, ymm12
	vpmadd52luq ymm16, ymm4, ymm13
	vpmadd52luq ymm16, ymm3, ymm14
	vpmadd52luq ymm16, ymm2, ymm15
	vpsllq ymm23, ymm23, 4
	vpaddq ymm23, ymm16, ymm23
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm11
	vpmadd52luq ymm16, ymm6, ymm12
	vpmadd52luq ymm16, ymm5, ymm13
	vpmadd52luq ymm16, ymm4, ymm14
	vpmadd52luq ymm16, ymm3, ymm15
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm16, ymm22
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm12
	vpmadd52luq ymm16, ymm6, ymm13
	vpmadd52luq ymm16, ymm5, ymm14
	vpmadd52luq ymm16, ymm4, ymm15
	vpsllq ymm21, ymm21, 4
	vpaddq ymm21, ymm16, ymm21
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm13
	vpmadd52luq ymm16, ymm6, ymm14
	vpmadd52luq ymm16, ymm5, ymm15
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm16, ymm20
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm14
	vpmadd52luq ymm16, ymm6, ymm15
	vpsllq ymm19, ymm19, 4
	vpaddq ymm19, ymm16, ymm19
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm15
	vpsllq ymm18, ymm18, 4
	vpaddq ymm18, ymm16, ymm18
	vpsllq ymm17, ymm17, 4
	vpmadd52luq ymm24, ymm18, YMMWORD PTR [r10+1024]
	vpaddq ymm24, ymm24, ymm18
	vpmadd52luq ymm23, ymm17, YMMWORD PTR [r10+1024]
	vpaddq ymm23, ymm23, ymm17
	vpsraq ymm16, ymm18, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm23, ymm23, ymm16
	vpsraq ymm16, ymm17, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm22, ymm22, ymm16
	vpaddq ymm25, ymm25, ymm17
	vpaddq ymm25, ymm25, ymm19
	vpsraq ymm16, ymm25, 32
	vpsubq ymm17, ymm19, ymm17
	vpaddq ymm17, ymm16, ymm17
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm24, ymm24, ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3264]
	vpaddq ymm16, ymm16, ymm24
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm24
	vpaddq ymm31, ymm31, ymm23
	vpsraq ymm14, ymm31, 32
	vpsubq ymm14, ymm14, ymm23
	vpaddq ymm30, ymm30, ymm22
	vpaddq ymm30, ymm30, ymm24
	vpsraq ymm13, ymm30, 32
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm13, ymm24
	vpaddq ymm29, ymm29, ymm21
	vpaddq ymm29, ymm29, ymm23
	vpsraq ymm13, ymm29, 32
	vpsubq ymm23, ymm23, ymm21
	vpaddq ymm23, ymm13, ymm23
	vpaddq ymm28, ymm28, ymm20
	vpaddq ymm28, ymm28, ymm22
	vpsraq ymm13, ymm28, 32
	vpsubq ymm22, ymm22, ymm20
	vpaddq ymm22, ymm13, ymm22
	vpaddq ymm27, ymm27, ymm19
	vpaddq ymm27, ymm27, ymm21
	vpsraq ymm13, ymm27, 32
	vpsubq ymm21, ymm21, ymm19
	vpaddq ymm21, ymm13, ymm21
	vpaddq ymm26, ymm26, ymm18
	vpaddq ymm26, ymm26, ymm20
	vpsraq ymm19, ymm26, 32
	vpsubq ymm20, ymm20, ymm18
	vpaddq ymm20, ymm19, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm16, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+1088]
	vpshufb ymm18, ymm15, ymm18
	vpaddq ymm0, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
	vpandq ymm19, ymm31, ymm19
	vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
	vpshufb ymm31, ymm14, ymm31
	vpaddq ymm31, ymm19, ymm31
	vpsrlq ymm19, ymm15, 16
	vpaddq ymm1, ymm31, ymm19
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm30, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm24, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm14, 16
	vpaddq ymm2, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm29, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm23, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm24, 16
	vpaddq ymm3, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm28, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm22, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm23, 16
	vpaddq ymm4, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm27, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm21, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm22, 16
	vpaddq ymm5, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm26, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm20, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm21, 16
	vpaddq ymm6, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
	vpandq ymm31, ymm25, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
	vpshufb ymm30, ymm17, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm20, 16
	vpaddq ymm7, ymm31, ymm30
	ret
	.p2align 6
