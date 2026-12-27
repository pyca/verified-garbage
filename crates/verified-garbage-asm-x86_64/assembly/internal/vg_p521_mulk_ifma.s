// The functions of `src/internal/vg_p521_mulk_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mulk_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm11, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm19, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm16, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpaddq ymm28, ymm13, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+128]
	vpaddq ymm27, ymm21, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+160]
	vpaddq ymm26, ymm18, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+128]
	vpaddq ymm25, ymm15, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+192]
	vpaddq ymm24, ymm12, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+224]
	vpaddq ymm23, ymm20, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+256]
	vpaddq ymm22, ymm17, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10+288]
	vpaddq ymm21, ymm14, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+320]
	vmovdqu64 ymm19, YMMWORD PTR [r10+320]
	vmovdqu64 ymm18, YMMWORD PTR [r10+320]
	vmovdqu64 ymm17, YMMWORD PTR [r10+352]
	vmovdqu64 ymm16, YMMWORD PTR [r10+352]
	vmovdqu64 ymm15, YMMWORD PTR [r10+352]
	vpaddq ymm14, ymm3, ymm3
	vpaddq ymm13, ymm1, ymm1
	vpaddq ymm12, ymm14, ymm13
	vpsubq ymm11, ymm27, ymm21
	vpmadd52luq ymm20, ymm12, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm13
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm12, ymm11
	vpmadd52luq ymm19, ymm12, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm12, ymm26
	vpaddq ymm12, ymm9, ymm5
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm3
	vpsubq ymm3, ymm31, ymm28
	vpmadd52luq ymm15, ymm12, ymm3
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm2
	vpxorq ymm2, ymm2, ymm2
	vpmadd52huq ymm2, ymm12, ymm3
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm12
	vpaddq ymm12, ymm6, ymm6
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm6
	vpaddq ymm6, ymm8, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm25
	vpsubq ymm25, ymm28, ymm22
	vpmadd52luq ymm19, ymm6, ymm25
	vpmadd52huq ymm21, ymm6, ymm25
	vpmadd52luq ymm18, ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm28
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm6, ymm11
	vpaddq ymm1, ymm1, ymm8
	vpmadd52luq ymm16, ymm1, ymm3
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm6
	vpxorq ymm6, ymm6, ymm6
	vpmadd52huq ymm6, ymm1, ymm3
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm22
	vpsubq ymm22, ymm30, ymm27
	vpmadd52luq ymm15, ymm1, ymm22
	vpmadd52huq ymm2, ymm1, ymm22
	vpaddq ymm9, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm27
	vpaddq ymm27, ymm0, ymm9
	vpmadd52luq ymm20, ymm27, ymm25
	vpmadd52huq ymm13, ymm27, ymm25
	vpmadd52luq ymm19, ymm27, ymm11
	vpmadd52huq ymm21, ymm27, ymm11
	vpmadd52luq ymm18, ymm27, ymm26
	vpmadd52huq ymm28, ymm27, ymm26
	vpaddq ymm27, ymm4, ymm0
	vpmadd52luq ymm17, ymm27, ymm3
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm1
	vpxorq ymm1, ymm1, ymm1
	vpmadd52huq ymm1, ymm27, ymm3
	vpmadd52luq ymm16, ymm27, ymm22
	vpmadd52huq ymm6, ymm27, ymm22
	vpsubq ymm3, ymm29, ymm26
	vpmadd52luq ymm15, ymm27, ymm3
	vpmadd52huq ymm2, ymm27, ymm3
	vpaddq ymm4, ymm4, ymm4
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm27
	vpaddq ymm27, ymm12, ymm4
	vpmadd52luq ymm20, ymm27, ymm26
	vpmadd52huq ymm13, ymm27, ymm26
	vpaddq ymm27, ymm7, ymm14
	vpmadd52luq ymm17, ymm27, ymm22
	vpmadd52huq ymm1, ymm27, ymm22
	vpmadd52luq ymm16, ymm27, ymm3
	vpmadd52huq ymm6, ymm27, ymm3
	vpaddq ymm22, ymm5, ymm14
	vpmadd52luq ymm18, ymm22, ymm25
	vpmadd52huq ymm28, ymm22, ymm25
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm9
	vpaddq ymm9, ymm10, ymm12
	vpmadd52luq ymm17, ymm9, ymm3
	vpmadd52huq ymm1, ymm9, ymm3
	vpsubq ymm3, ymm29, ymm23
	vmovdqu64 YMMWORD PTR [rdi+5184], ymm29
	vpsubq ymm29, ymm3, ymm26
	vmovdqu64 YMMWORD PTR [rdi+5216], ymm26
	vmovdqa64 ymm26, ymm20
	vpmadd52luq ymm26, ymm12, ymm29
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm9
	vmovdqa64 ymm9, ymm13
	vpmadd52huq ymm9, ymm12, ymm29
	vpsubq ymm12, ymm30, ymm24
	vpsubq ymm11, ymm12, ymm11
	vpmadd52luq ymm26, ymm14, ymm11
	vpmadd52huq ymm9, ymm14, ymm11
	vmovdqu64 YMMWORD PTR [rdi+5280], ymm30
	vmovdqa64 ymm30, ymm19
	vpmadd52luq ymm30, ymm14, ymm29
	vmovdqu64 YMMWORD PTR [rdi+5312], ymm27
	vmovdqa64 ymm27, ymm21
	vpmadd52huq ymm27, ymm14, ymm29
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4928]
	vmovdqu64 YMMWORD PTR [rdi+5344], ymm4
	vpsubq ymm4, ymm31, ymm14
	vpsubq ymm25, ymm4, ymm25
	vpmadd52luq ymm26, ymm0, ymm25
	vpmadd52huq ymm9, ymm0, ymm25
	vpmadd52luq ymm30, ymm0, ymm11
	vpmadd52huq ymm27, ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+5376], ymm31
	vmovdqa64 ymm31, ymm18
	vpmadd52luq ymm31, ymm0, ymm29
	vmovdqu64 YMMWORD PTR [rdi+5408], ymm22
	vmovdqa64 ymm22, ymm28
	vpmadd52huq ymm22, ymm0, ymm29
	vpmadd52luq ymm30, ymm8, ymm25
	vpmadd52huq ymm27, ymm8, ymm25
	vpmadd52luq ymm31, ymm8, ymm11
	vpmadd52huq ymm22, ymm8, ymm11
	vpmadd52luq ymm31, ymm5, ymm25
	vpmadd52huq ymm22, ymm5, ymm25
	vpsubq ymm29, ymm17, ymm26
	vpsubq ymm25, ymm1, ymm9
	vpsubq ymm17, ymm16, ymm30
	vpsubq ymm16, ymm6, ymm27
	vpsubq ymm15, ymm15, ymm31
	vpsubq ymm11, ymm2, ymm22
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4896]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4832]
	vpaddq ymm6, ymm6, ymm2
	vpaddq ymm1, ymm6, ymm6
	vpmadd52luq ymm26, ymm1, ymm23
	vpmadd52huq ymm9, ymm1, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm25
	vpaddq ymm25, ymm2, ymm0
	vpmadd52luq ymm20, ymm25, ymm4
	vpmadd52huq ymm13, ymm25, ymm4
	vpmadd52luq ymm19, ymm25, ymm12
	vpmadd52huq ymm21, ymm25, ymm12
	vpmadd52luq ymm18, ymm25, ymm3
	vpmadd52huq ymm28, ymm25, ymm3
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4800]
	vpaddq ymm25, ymm25, ymm10
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm29
	vpaddq ymm29, ymm25, ymm25
	vmovdqu64 YMMWORD PTR [rdi+5440], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4768]
	vmovdqu64 YMMWORD PTR [rdi+5472], ymm16
	vpsubq ymm16, ymm24, ymm6
	vpmadd52luq ymm26, ymm29, ymm16
	vpmadd52huq ymm9, ymm29, ymm16
	vpmadd52luq ymm30, ymm29, ymm23
	vpmadd52huq ymm27, ymm29, ymm23
	vpaddq ymm10, ymm10, ymm8
	vpmadd52luq ymm19, ymm10, ymm4
	vpmadd52huq ymm21, ymm10, ymm4
	vpmadd52luq ymm18, ymm10, ymm12
	vpmadd52huq ymm28, ymm10, ymm12
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm0, ymm10
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5024]
	vmovdqu64 YMMWORD PTR [rdi+5504], ymm17
	vpsubq ymm17, ymm14, ymm0
	vpmadd52luq ymm26, ymm10, ymm17
	vpmadd52huq ymm9, ymm10, ymm17
	vpmadd52luq ymm30, ymm10, ymm16
	vpmadd52huq ymm27, ymm10, ymm16
	vpmadd52luq ymm31, ymm10, ymm23
	vpmadd52huq ymm22, ymm10, ymm23
	vpmadd52luq ymm20, ymm12, YMMWORD PTR [rdi+5408]
	vpmadd52huq ymm13, ymm12, YMMWORD PTR [rdi+5408]
	vpmadd52luq ymm19, ymm3, YMMWORD PTR [rdi+5408]
	vpmadd52huq ymm21, ymm3, YMMWORD PTR [rdi+5408]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+5344]
	vpaddq ymm12, ymm8, ymm12
	vpmadd52luq ymm30, ymm12, ymm17
	vpmadd52huq ymm27, ymm12, ymm17
	vpmadd52luq ymm31, ymm12, ymm16
	vpmadd52huq ymm22, ymm12, ymm16
	vpaddq ymm16, ymm7, ymm5
	vpmadd52luq ymm18, ymm16, ymm4
	vpmadd52huq ymm28, ymm16, ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+4736]
	vpaddq ymm16, ymm5, ymm16
	vpmadd52luq ymm31, ymm16, ymm17
	vpmadd52huq ymm22, ymm16, ymm17
	vpmadd52luq ymm20, ymm3, YMMWORD PTR [rdi+4992]
	vpmadd52huq ymm13, ymm3, YMMWORD PTR [rdi+4992]
	vmovdqu64 ymm17, YMMWORD PTR [r10+384]
	vmovdqu64 ymm8, YMMWORD PTR [r10+384]
	vpsubq ymm18, ymm18, ymm31
	vpsubq ymm28, ymm28, ymm22
	vmovdqu64 ymm7, YMMWORD PTR [r10+416]
	vpaddq ymm7, ymm18, ymm7
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5312]
	vpaddq ymm5, ymm18, ymm16
	vpmadd52luq ymm7, ymm5, ymm14
	vpmadd52huq ymm28, ymm5, ymm14
	vmovdqu64 ymm4, YMMWORD PTR [rdi+5248]
	vpaddq ymm3, ymm4, ymm12
	vpmadd52luq ymm7, ymm3, ymm24
	vpmadd52huq ymm28, ymm3, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
	vpaddq ymm22, ymm2, ymm22
	vpaddq ymm2, ymm22, ymm10
	vpmadd52luq ymm7, ymm2, ymm23
	vpmadd52huq ymm28, ymm2, ymm23
	vpaddq ymm12, ymm12, ymm1
	vmovdqa64 ymm1, ymm30
	vpmadd52luq ymm1, ymm12, ymm0
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm7
	vmovdqa64 ymm7, ymm27
	vpmadd52huq ymm7, ymm12, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm28
	vmovdqu64 ymm28, YMMWORD PTR [rdi+4864]
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm31
	vpaddq ymm31, ymm28, ymm28
	vpaddq ymm31, ymm10, ymm31
	vpmadd52luq ymm1, ymm31, ymm6
	vpmadd52huq ymm7, ymm31, ymm6
	vpaddq ymm28, ymm28, ymm18
	vpmadd52luq ymm15, ymm28, YMMWORD PTR [rdi+4960]
	vpmadd52huq ymm11, ymm28, YMMWORD PTR [rdi+4960]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5088]
	vpaddq ymm10, ymm18, ymm4
	vpmadd52luq ymm15, ymm10, YMMWORD PTR [rdi+5056]
	vpmadd52huq ymm11, ymm10, YMMWORD PTR [rdi+5056]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+5120]
	vpaddq ymm22, ymm4, ymm22
	vpmadd52luq ymm15, ymm22, YMMWORD PTR [rdi+5216]
	vpmadd52huq ymm11, ymm22, YMMWORD PTR [rdi+5216]
	vpsubq ymm30, ymm19, ymm30
	vpsubq ymm27, ymm21, ymm27
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm15
	vmovdqu64 ymm15, YMMWORD PTR [r10+416]
	vpaddq ymm15, ymm30, ymm15
	vpmadd52luq ymm15, ymm3, ymm14
	vpmadd52huq ymm27, ymm3, ymm14
	vpmadd52luq ymm15, ymm2, ymm24
	vpmadd52huq ymm27, ymm2, ymm24
	vpaddq ymm30, ymm16, ymm29
	vpmadd52luq ymm15, ymm30, ymm23
	vpmadd52huq ymm27, ymm30, ymm23
	vmovdqa64 ymm29, ymm26
	vpmadd52luq ymm29, ymm31, ymm0
	vmovdqa64 ymm16, ymm9
	vpmadd52huq ymm16, ymm31, ymm0
	vpaddq ymm31, ymm25, ymm18
	vpaddq ymm25, ymm31, ymm31
	vpmadd52luq ymm29, ymm25, ymm6
	vpmadd52huq ymm16, ymm25, ymm6
	vpsubq ymm25, ymm8, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm21, ymm19, ymm21
	vmovdqu64 ymm19, YMMWORD PTR [rdi+5504]
	vpsubq ymm25, ymm25, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [rdi+5472]
	vpsubq ymm21, ymm21, ymm18
	vpmadd52luq ymm19, ymm10, YMMWORD PTR [rdi+4960]
	vpmadd52huq ymm18, ymm10, YMMWORD PTR [rdi+4960]
	vpmadd52luq ymm19, ymm22, YMMWORD PTR [rdi+5056]
	vpmadd52huq ymm18, ymm22, YMMWORD PTR [rdi+5056]
	vpmadd52luq ymm19, ymm5, YMMWORD PTR [rdi+5216]
	vpmadd52huq ymm18, ymm5, YMMWORD PTR [rdi+5216]
	vpsubq ymm26, ymm20, ymm26
	vpsubq ymm9, ymm13, ymm9
	vmovdqu64 ymm8, YMMWORD PTR [r10+320]
	vpaddq ymm8, ymm26, ymm8
	vpmadd52luq ymm8, ymm2, ymm14
	vpmadd52huq ymm9, ymm2, ymm14
	vpmadd52luq ymm8, ymm30, ymm24
	vpmadd52huq ymm9, ymm30, ymm24
	vpmadd52luq ymm8, ymm12, ymm23
	vpmadd52huq ymm9, ymm12, ymm23
	vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5376]
	vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5376]
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5440]
	vpaddq ymm31, ymm31, ymm4
	vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5280]
	vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5280]
	vpmadd52luq ymm25, ymm28, YMMWORD PTR [rdi+5184]
	vpmadd52huq ymm21, ymm28, YMMWORD PTR [rdi+5184]
	vpsubq ymm26, ymm17, ymm20
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm24, ymm24, ymm13
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4800]
	vpsubq ymm26, ymm26, ymm23
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4896]
	vpsubq ymm24, ymm24, ymm20
	vpmadd52luq ymm23, ymm22, YMMWORD PTR [rdi+4960]
	vpmadd52huq ymm20, ymm22, YMMWORD PTR [rdi+4960]
	vpmadd52luq ymm23, ymm5, YMMWORD PTR [rdi+5056]
	vpmadd52huq ymm20, ymm5, YMMWORD PTR [rdi+5056]
	vpmadd52luq ymm23, ymm3, YMMWORD PTR [rdi+5216]
	vpmadd52huq ymm20, ymm3, YMMWORD PTR [rdi+5216]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4736]
	vpmadd52luq ymm22, ymm30, ymm0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4992]
	vpmadd52huq ymm17, ymm30, ymm0
	vpmadd52luq ymm22, ymm12, ymm6
	vpmadd52huq ymm17, ymm12, ymm6
	vpmadd52luq ymm26, ymm31, YMMWORD PTR [rdi+5376]
	vpmadd52huq ymm24, ymm31, YMMWORD PTR [rdi+5376]
	vpmadd52luq ymm26, ymm28, YMMWORD PTR [rdi+5280]
	vpmadd52huq ymm24, ymm28, YMMWORD PTR [rdi+5280]
	vpmadd52luq ymm26, ymm10, YMMWORD PTR [rdi+5184]
	vpmadd52huq ymm24, ymm10, YMMWORD PTR [rdi+5184]
	vpsllq ymm31, ymm27, 5
	vpaddq ymm31, ymm29, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [rdi+4832]
	vpsllq ymm30, ymm30, 5
	vpaddq ymm30, ymm1, ymm30
	vpsllq ymm29, ymm20, 5
	vpaddq ymm29, ymm22, ymm29
	vpsllq ymm28, ymm18, 5
	vpaddq ymm28, ymm8, ymm28
	vpsllq ymm27, ymm11, 5
	vpaddq ymm27, ymm15, ymm27
	vpsllq ymm24, ymm24, 5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
	vpaddq ymm24, ymm22, ymm24
	vpsllq ymm22, ymm21, 5
	vpaddq ymm23, ymm23, ymm22
	vpsllq ymm22, ymm16, 4
	vpaddq ymm22, ymm19, ymm22
	vpsllq ymm21, ymm7, 4
	vmovdqu64 ymm20, YMMWORD PTR [rdi+5248]
	vpaddq ymm21, ymm20, ymm21
	vpsllq ymm20, ymm17, 4
	vpaddq ymm26, ymm26, ymm20
	vpsllq ymm20, ymm9, 4
	vpaddq ymm25, ymm25, ymm20
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm31, ymm20
	vpsrlq ymm19, ymm27, 47
	vpaddq ymm0, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm30, ymm20
	vpsrlq ymm19, ymm24, 47
	vpaddq ymm8, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm29, ymm20
	vpsrlq ymm19, ymm23, 47
	vpaddq ymm5, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+448]
	vpandq ymm20, ymm28, ymm20
	vpsrlq ymm19, ymm22, 47
	vpaddq ymm2, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [r10+160]
	vpandq ymm20, ymm27, ymm20
	vpsrlq ymm27, ymm21, 47
	vpaddq ymm10, ymm20, ymm27
	vmovdqu64 ymm27, YMMWORD PTR [r10+160]
	vpandq ymm27, ymm24, ymm27
	vpsrlq ymm24, ymm26, 47
	vpaddq ymm7, ymm27, ymm24
	vmovdqu64 ymm27, YMMWORD PTR [r10+160]
	vpandq ymm27, ymm23, ymm27
	vpsrlq ymm24, ymm25, 47
	vpaddq ymm4, ymm27, ymm24
	vmovdqu64 ymm27, YMMWORD PTR [r10+160]
	vpandq ymm27, ymm22, ymm27
	vpsrlq ymm31, ymm31, 48
	vpaddq ymm1, ymm27, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vpandq ymm31, ymm21, ymm31
	vpsrlq ymm30, ymm30, 48
	vpaddq ymm9, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vpandq ymm31, ymm26, ymm31
	vpsrlq ymm30, ymm29, 48
	vpaddq ymm6, ymm31, ymm30
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vpandq ymm31, ymm25, ymm31
	vpsrlq ymm30, ymm28, 48
	vpaddq ymm3, ymm31, ymm30
	ret
	.p2align 6
