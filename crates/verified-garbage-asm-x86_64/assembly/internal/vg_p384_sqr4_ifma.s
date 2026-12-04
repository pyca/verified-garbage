// The functions of `src/internal/vg_p384_sqr4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sqr4_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vpxorq ymm31, ymm31, ymm31
	vpmadd52luq ymm31, ymm0, ymm0
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm0, ymm0
	vpaddq ymm29, ymm0, ymm0
	vpxorq ymm28, ymm28, ymm28
	vpmadd52luq ymm28, ymm29, ymm1
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm29, ymm1
	vpxorq ymm26, ymm26, ymm26
	vpmadd52luq ymm26, ymm29, ymm2
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm29, ymm2
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm29, ymm3
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm29, ymm3
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm29, ymm4
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm29, ymm4
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm29, ymm5
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm29, ymm5
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm29, ymm6
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm29, ymm6
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm29, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm29, ymm7
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm28, ymm30
	vpmadd52luq ymm26, ymm1, ymm1
	vpmadd52huq ymm25, ymm1, ymm1
	vpaddq ymm29, ymm1, ymm1
	vpmadd52luq ymm24, ymm29, ymm2
	vpmadd52huq ymm23, ymm29, ymm2
	vpmadd52luq ymm22, ymm29, ymm3
	vpmadd52huq ymm21, ymm29, ymm3
	vpmadd52luq ymm20, ymm29, ymm4
	vpmadd52huq ymm19, ymm29, ymm4
	vpmadd52luq ymm18, ymm29, ymm5
	vpmadd52huq ymm17, ymm29, ymm5
	vpmadd52luq ymm16, ymm29, ymm6
	vpmadd52huq ymm15, ymm29, ymm6
	vpxorq ymm28, ymm28, ymm28
	vpmadd52luq ymm28, ymm29, ymm7
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm29, ymm7
	vpsllq ymm29, ymm27, 4
	vpaddq ymm29, ymm26, ymm29
	vpsllq ymm27, ymm25, 4
	vpaddq ymm27, ymm24, ymm27
	vpmadd52luq ymm22, ymm2, ymm2
	vpmadd52huq ymm21, ymm2, ymm2
	vpaddq ymm26, ymm2, ymm2
	vpmadd52luq ymm20, ymm26, ymm3
	vpmadd52huq ymm19, ymm26, ymm3
	vpmadd52luq ymm18, ymm26, ymm4
	vpmadd52huq ymm17, ymm26, ymm4
	vpmadd52luq ymm16, ymm26, ymm5
	vpmadd52huq ymm15, ymm26, ymm5
	vpmadd52luq ymm28, ymm26, ymm6
	vpmadd52huq ymm14, ymm26, ymm6
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm26, ymm7
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm26, ymm7
	vpsllq ymm26, ymm23, 4
	vpaddq ymm26, ymm22, ymm26
	vpsllq ymm23, ymm21, 4
	vpaddq ymm23, ymm20, ymm23
	vpmadd52luq ymm18, ymm3, ymm3
	vpmadd52huq ymm17, ymm3, ymm3
	vpaddq ymm22, ymm3, ymm3
	vpmadd52luq ymm16, ymm22, ymm4
	vpmadd52huq ymm15, ymm22, ymm4
	vpmadd52luq ymm28, ymm22, ymm5
	vpmadd52huq ymm14, ymm22, ymm5
	vpmadd52luq ymm25, ymm22, ymm6
	vpmadd52huq ymm24, ymm22, ymm6
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm22, ymm7
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm22, ymm7
	vpsllq ymm22, ymm19, 4
	vpaddq ymm22, ymm18, ymm22
	vpsllq ymm19, ymm17, 4
	vpaddq ymm19, ymm16, ymm19
	vpmadd52luq ymm28, ymm4, ymm4
	vpmadd52huq ymm14, ymm4, ymm4
	vpaddq ymm18, ymm4, ymm4
	vpmadd52luq ymm25, ymm18, ymm5
	vpmadd52huq ymm24, ymm18, ymm5
	vpmadd52luq ymm21, ymm18, ymm6
	vpmadd52huq ymm20, ymm18, ymm6
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm18, ymm7
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm18, ymm7
	vpsllq ymm18, ymm15, 4
	vpaddq ymm28, ymm28, ymm18
	vpsllq ymm18, ymm14, 4
	vpaddq ymm25, ymm25, ymm18
	vpmadd52luq ymm21, ymm5, ymm5
	vpmadd52huq ymm20, ymm5, ymm5
	vpaddq ymm18, ymm5, ymm5
	vpmadd52luq ymm17, ymm18, ymm6
	vpmadd52huq ymm16, ymm18, ymm6
	vpxorq ymm15, ymm15, ymm15
	vpmadd52luq ymm15, ymm18, ymm7
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm18, ymm7
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm21, ymm24
	vpsllq ymm21, ymm20, 4
	vpaddq ymm21, ymm17, ymm21
	vpmadd52luq ymm15, ymm6, ymm6
	vpmadd52huq ymm14, ymm6, ymm6
	vpaddq ymm20, ymm6, ymm6
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm20, ymm7
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm20, ymm7
	vpsllq ymm20, ymm16, 4
	vpaddq ymm20, ymm15, ymm20
	vpsllq ymm16, ymm14, 4
	vpaddq ymm18, ymm18, ymm16
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm7, ymm7
	vpsllq ymm17, ymm17, 4
	vpaddq ymm17, ymm16, ymm17
	vpsllq ymm16, ymm15, 4
	vpsllq ymm15, ymm28, 32
	vmovdqu64 ymm14, YMMWORD PTR [r10+96]
	vpandq ymm14, ymm15, ymm14
	vpsllq ymm15, ymm25, 32
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm15, ymm13
	vpsrlq ymm15, ymm28, 16
	vpaddq ymm15, ymm13, ymm15
	vpsllq ymm13, ymm24, 32
	vmovdqu64 ymm12, YMMWORD PTR [r10+96]
	vpandq ymm12, ymm13, ymm12
	vpsrlq ymm13, ymm25, 16
	vpaddq ymm13, ymm12, ymm13
	vpsllq ymm12, ymm21, 32
	vmovdqu64 ymm11, YMMWORD PTR [r10+96]
	vpandq ymm11, ymm12, ymm11
	vpsrlq ymm12, ymm24, 16
	vpaddq ymm12, ymm11, ymm12
	vpsllq ymm11, ymm20, 32
	vmovdqu64 ymm10, YMMWORD PTR [r10+96]
	vpandq ymm10, ymm11, ymm10
	vpsrlq ymm11, ymm21, 16
	vpaddq ymm11, ymm10, ymm11
	vpsllq ymm10, ymm18, 32
	vmovdqu64 ymm9, YMMWORD PTR [r10+96]
	vpandq ymm9, ymm10, ymm9
	vpsrlq ymm10, ymm20, 16
	vpaddq ymm10, ymm9, ymm10
	vpsllq ymm9, ymm17, 32
	vmovdqu64 ymm8, YMMWORD PTR [r10+96]
	vpandq ymm8, ymm9, ymm8
	vpsrlq ymm9, ymm18, 16
	vpaddq ymm9, ymm8, ymm9
	vpsllq ymm8, ymm16, 32
	vmovdqu64 ymm7, YMMWORD PTR [r10+96]
	vpandq ymm7, ymm8, ymm7
	vpsrlq ymm8, ymm17, 16
	vpaddq ymm8, ymm7, ymm8
	vpsrlq ymm7, ymm16, 16
	vpaddq ymm6, ymm28, ymm14
	vpaddq ymm5, ymm25, ymm15
	vpaddq ymm4, ymm24, ymm13
	vpaddq ymm3, ymm21, ymm12
	vpaddq ymm2, ymm20, ymm11
	vpaddq ymm1, ymm18, ymm10
	vpaddq ymm0, ymm17, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3264], ymm1
	vpaddq ymm1, ymm16, ymm8
	vpsubq ymm0, ymm0, ymm7
	vpsubq ymm28, ymm28, ymm14
	vpaddq ymm31, ymm31, ymm28
	vpsubq ymm28, ymm25, ymm15
	vpaddq ymm30, ymm30, ymm28
	vpsubq ymm28, ymm24, ymm13
	vpaddq ymm29, ymm29, ymm28
	vpaddq ymm29, ymm29, ymm6
	vpsubq ymm28, ymm21, ymm12
	vpaddq ymm28, ymm27, ymm28
	vpaddq ymm28, ymm28, ymm5
	vpsubq ymm27, ymm20, ymm11
	vpaddq ymm27, ymm26, ymm27
	vpaddq ymm27, ymm27, ymm4
	vpsubq ymm26, ymm18, ymm10
	vpaddq ymm26, ymm23, ymm26
	vpaddq ymm26, ymm26, ymm3
	vpsubq ymm25, ymm17, ymm9
	vpaddq ymm25, ymm22, ymm25
	vpaddq ymm6, ymm25, ymm2
	vpsubq ymm25, ymm16, ymm8
	vpaddq ymm25, ymm19, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3264]
	vpaddq ymm25, ymm25, ymm24
	vpsllq ymm24, ymm0, 32
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm24, ymm23
	vpsllq ymm24, ymm1, 32
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm24, ymm22
	vpsraq ymm24, ymm0, 16
	vpaddq ymm24, ymm22, ymm24
	vpsllq ymm22, ymm7, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm22, ymm21
	vpsrlq ymm22, ymm1, 16
	vpaddq ymm22, ymm21, ymm22
	vpsrlq ymm21, ymm7, 16
	vpsubq ymm20, ymm0, ymm23
	vpaddq ymm31, ymm31, ymm20
	vpsubq ymm20, ymm1, ymm24
	vpaddq ymm30, ymm30, ymm20
	vpsubq ymm20, ymm7, ymm22
	vpaddq ymm29, ymm29, ymm20
	vpaddq ymm23, ymm0, ymm23
	vpaddq ymm2, ymm29, ymm23
	vpsubq ymm29, ymm28, ymm21
	vpaddq ymm28, ymm1, ymm24
	vpaddq ymm3, ymm29, ymm28
	vpaddq ymm29, ymm7, ymm22
	vpaddq ymm4, ymm27, ymm29
	vpaddq ymm5, ymm26, ymm21
	vmovdqa64 ymm0, ymm31
	vmovdqa64 ymm1, ymm30
	vmovdqa64 ymm7, ymm25
	ret
	.p2align 6
