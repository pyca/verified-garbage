// The functions of `src/internal/vg_p384_mul4_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul4_ifma:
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
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm8, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm9, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm10, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm11, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm12, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm13, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm14, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm15, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm8, YMMWORD PTR [r10+96]
	vpandq ymm8, ymm31, ymm8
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
	vpaddq ymm9, ymm24, ymm31
	vpaddq ymm10, ymm23, ymm30
	vpaddq ymm11, ymm22, ymm29
	vpaddq ymm12, ymm20, ymm28
	vpaddq ymm13, ymm19, ymm27
	vpaddq ymm14, ymm18, ymm26
	vpaddq ymm15, ymm21, ymm25
	vpxorq ymm31, ymm31, ymm31
	vpmadd52luq ymm31, ymm0, ymm8
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm0, ymm8
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm0, ymm9
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm0, ymm9
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm0, ymm10
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm0, ymm10
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm0, ymm11
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm11
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm0, ymm12
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm0, ymm12
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm0, ymm13
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm13
	vpxorq ymm19, ymm19, ymm19
	vpmadd52luq ymm19, ymm0, ymm14
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm0, ymm14
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, ymm15
	vpxorq ymm16, ymm16, ymm16
	vpmadd52huq ymm16, ymm0, ymm15
	vpmadd52luq ymm29, ymm1, ymm8
	vpmadd52huq ymm28, ymm1, ymm8
	vpmadd52luq ymm27, ymm1, ymm9
	vpmadd52huq ymm26, ymm1, ymm9
	vpmadd52luq ymm25, ymm1, ymm10
	vpmadd52huq ymm24, ymm1, ymm10
	vpmadd52luq ymm23, ymm1, ymm11
	vpmadd52huq ymm22, ymm1, ymm11
	vpmadd52luq ymm21, ymm1, ymm12
	vpmadd52huq ymm20, ymm1, ymm12
	vpmadd52luq ymm19, ymm1, ymm13
	vpmadd52huq ymm18, ymm1, ymm13
	vpmadd52luq ymm17, ymm1, ymm14
	vpmadd52huq ymm16, ymm1, ymm14
	vpxorq ymm0, ymm0, ymm0
	vpmadd52luq ymm0, ymm1, ymm15
	vmovdqu64 YMMWORD PTR [rdi+3264], ymm31
	vpxorq ymm31, ymm31, ymm31
	vpmadd52huq ymm31, ymm1, ymm15
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm29, ymm30
	vpmadd52luq ymm27, ymm2, ymm8
	vpmadd52huq ymm26, ymm2, ymm8
	vpmadd52luq ymm25, ymm2, ymm9
	vpmadd52huq ymm24, ymm2, ymm9
	vpmadd52luq ymm23, ymm2, ymm10
	vpmadd52huq ymm22, ymm2, ymm10
	vpmadd52luq ymm21, ymm2, ymm11
	vpmadd52huq ymm20, ymm2, ymm11
	vpmadd52luq ymm19, ymm2, ymm12
	vpmadd52huq ymm18, ymm2, ymm12
	vpmadd52luq ymm17, ymm2, ymm13
	vpmadd52huq ymm16, ymm2, ymm13
	vpmadd52luq ymm0, ymm2, ymm14
	vpmadd52huq ymm31, ymm2, ymm14
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm2, ymm15
	vpxorq ymm1, ymm1, ymm1
	vpmadd52huq ymm1, ymm2, ymm15
	vpsllq ymm28, ymm28, 4
	vpaddq ymm28, ymm27, ymm28
	vpmadd52luq ymm25, ymm3, ymm8
	vpmadd52huq ymm24, ymm3, ymm8
	vpmadd52luq ymm23, ymm3, ymm9
	vpmadd52huq ymm22, ymm3, ymm9
	vpmadd52luq ymm21, ymm3, ymm10
	vpmadd52huq ymm20, ymm3, ymm10
	vpmadd52luq ymm19, ymm3, ymm11
	vpmadd52huq ymm18, ymm3, ymm11
	vpmadd52luq ymm17, ymm3, ymm12
	vpmadd52huq ymm16, ymm3, ymm12
	vpmadd52luq ymm0, ymm3, ymm13
	vpmadd52huq ymm31, ymm3, ymm13
	vpmadd52luq ymm29, ymm3, ymm14
	vpmadd52huq ymm1, ymm3, ymm14
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm3, ymm15
	vpxorq ymm2, ymm2, ymm2
	vpmadd52huq ymm2, ymm3, ymm15
	vpsllq ymm26, ymm26, 4
	vpaddq ymm26, ymm25, ymm26
	vpmadd52luq ymm23, ymm4, ymm8
	vpmadd52huq ymm22, ymm4, ymm8
	vpmadd52luq ymm21, ymm4, ymm9
	vpmadd52huq ymm20, ymm4, ymm9
	vpmadd52luq ymm19, ymm4, ymm10
	vpmadd52huq ymm18, ymm4, ymm10
	vpmadd52luq ymm17, ymm4, ymm11
	vpmadd52huq ymm16, ymm4, ymm11
	vpmadd52luq ymm0, ymm4, ymm12
	vpmadd52huq ymm31, ymm4, ymm12
	vpmadd52luq ymm29, ymm4, ymm13
	vpmadd52huq ymm1, ymm4, ymm13
	vpmadd52luq ymm27, ymm4, ymm14
	vpmadd52huq ymm2, ymm4, ymm14
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm4, ymm15
	vpxorq ymm3, ymm3, ymm3
	vpmadd52huq ymm3, ymm4, ymm15
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm23, ymm24
	vpmadd52luq ymm21, ymm5, ymm8
	vpmadd52huq ymm20, ymm5, ymm8
	vpmadd52luq ymm19, ymm5, ymm9
	vpmadd52huq ymm18, ymm5, ymm9
	vpmadd52luq ymm17, ymm5, ymm10
	vpmadd52huq ymm16, ymm5, ymm10
	vpmadd52luq ymm0, ymm5, ymm11
	vpmadd52huq ymm31, ymm5, ymm11
	vpmadd52luq ymm29, ymm5, ymm12
	vpmadd52huq ymm1, ymm5, ymm12
	vpmadd52luq ymm27, ymm5, ymm13
	vpmadd52huq ymm2, ymm5, ymm13
	vpmadd52luq ymm25, ymm5, ymm14
	vpmadd52huq ymm3, ymm5, ymm14
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm5, ymm15
	vpxorq ymm4, ymm4, ymm4
	vpmadd52huq ymm4, ymm5, ymm15
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm21, ymm22
	vpmadd52luq ymm19, ymm6, ymm8
	vpmadd52huq ymm18, ymm6, ymm8
	vpmadd52luq ymm17, ymm6, ymm9
	vpmadd52huq ymm16, ymm6, ymm9
	vpmadd52luq ymm0, ymm6, ymm10
	vpmadd52huq ymm31, ymm6, ymm10
	vpmadd52luq ymm29, ymm6, ymm11
	vpmadd52huq ymm1, ymm6, ymm11
	vpmadd52luq ymm27, ymm6, ymm12
	vpmadd52huq ymm2, ymm6, ymm12
	vpmadd52luq ymm25, ymm6, ymm13
	vpmadd52huq ymm3, ymm6, ymm13
	vpmadd52luq ymm23, ymm6, ymm14
	vpmadd52huq ymm4, ymm6, ymm14
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm6, ymm15
	vpxorq ymm5, ymm5, ymm5
	vpmadd52huq ymm5, ymm6, ymm15
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm19, ymm20
	vpmadd52luq ymm17, ymm7, ymm8
	vpmadd52huq ymm16, ymm7, ymm8
	vpmadd52luq ymm0, ymm7, ymm9
	vpmadd52huq ymm31, ymm7, ymm9
	vpmadd52luq ymm29, ymm7, ymm10
	vpmadd52huq ymm1, ymm7, ymm10
	vpmadd52luq ymm27, ymm7, ymm11
	vpmadd52huq ymm2, ymm7, ymm11
	vpmadd52luq ymm25, ymm7, ymm12
	vpmadd52huq ymm3, ymm7, ymm12
	vpmadd52luq ymm23, ymm7, ymm13
	vpmadd52huq ymm4, ymm7, ymm13
	vpmadd52luq ymm21, ymm7, ymm14
	vpmadd52huq ymm5, ymm7, ymm14
	vpxorq ymm19, ymm19, ymm19
	vpmadd52luq ymm19, ymm7, ymm15
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm7, ymm15
	vpsllq ymm18, ymm18, 4
	vpaddq ymm18, ymm17, ymm18
	vpsllq ymm17, ymm16, 4
	vpaddq ymm17, ymm0, ymm17
	vpsllq ymm31, ymm31, 4
	vpaddq ymm31, ymm29, ymm31
	vpsllq ymm29, ymm1, 4
	vpaddq ymm29, ymm27, ymm29
	vpsllq ymm27, ymm2, 4
	vpaddq ymm27, ymm25, ymm27
	vpsllq ymm25, ymm3, 4
	vpaddq ymm25, ymm23, ymm25
	vpsllq ymm23, ymm4, 4
	vpaddq ymm23, ymm21, ymm23
	vpsllq ymm21, ymm5, 4
	vpaddq ymm21, ymm19, ymm21
	vpsllq ymm19, ymm14, 4
	vpsllq ymm16, ymm17, 32
	vmovdqu64 ymm15, YMMWORD PTR [r10+96]
	vpandq ymm15, ymm16, ymm15
	vpsllq ymm16, ymm31, 32
	vmovdqu64 ymm14, YMMWORD PTR [r10+96]
	vpandq ymm14, ymm16, ymm14
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm16, ymm14, ymm16
	vpsllq ymm14, ymm29, 32
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm14, ymm13
	vpsrlq ymm14, ymm31, 16
	vpaddq ymm14, ymm13, ymm14
	vpsllq ymm13, ymm27, 32
	vmovdqu64 ymm12, YMMWORD PTR [r10+96]
	vpandq ymm12, ymm13, ymm12
	vpsrlq ymm13, ymm29, 16
	vpaddq ymm13, ymm12, ymm13
	vpsllq ymm12, ymm25, 32
	vmovdqu64 ymm11, YMMWORD PTR [r10+96]
	vpandq ymm11, ymm12, ymm11
	vpsrlq ymm12, ymm27, 16
	vpaddq ymm12, ymm11, ymm12
	vpsllq ymm11, ymm23, 32
	vmovdqu64 ymm10, YMMWORD PTR [r10+96]
	vpandq ymm10, ymm11, ymm10
	vpsrlq ymm11, ymm25, 16
	vpaddq ymm11, ymm10, ymm11
	vpsllq ymm10, ymm21, 32
	vmovdqu64 ymm9, YMMWORD PTR [r10+96]
	vpandq ymm9, ymm10, ymm9
	vpsrlq ymm10, ymm23, 16
	vpaddq ymm10, ymm9, ymm10
	vpsllq ymm9, ymm19, 32
	vmovdqu64 ymm8, YMMWORD PTR [r10+96]
	vpandq ymm8, ymm9, ymm8
	vpsrlq ymm9, ymm21, 16
	vpaddq ymm9, ymm8, ymm9
	vpsrlq ymm8, ymm19, 16
	vpaddq ymm7, ymm17, ymm15
	vpaddq ymm6, ymm31, ymm16
	vpaddq ymm5, ymm29, ymm14
	vpaddq ymm4, ymm27, ymm13
	vpaddq ymm3, ymm25, ymm12
	vpaddq ymm2, ymm23, ymm11
	vpaddq ymm1, ymm21, ymm10
	vpaddq ymm0, ymm19, ymm9
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm17, ymm17, ymm15
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3264]
	vpaddq ymm17, ymm15, ymm17
	vpsubq ymm31, ymm31, ymm16
	vpaddq ymm31, ymm30, ymm31
	vpsubq ymm30, ymm29, ymm14
	vpaddq ymm30, ymm28, ymm30
	vpaddq ymm30, ymm30, ymm7
	vpsubq ymm29, ymm27, ymm13
	vpaddq ymm29, ymm26, ymm29
	vpaddq ymm29, ymm29, ymm6
	vpsubq ymm28, ymm25, ymm12
	vpaddq ymm28, ymm24, ymm28
	vpaddq ymm28, ymm28, ymm5
	vpsubq ymm27, ymm23, ymm11
	vpaddq ymm27, ymm22, ymm27
	vpaddq ymm27, ymm27, ymm4
	vpsubq ymm26, ymm21, ymm10
	vpaddq ymm26, ymm20, ymm26
	vpaddq ymm6, ymm26, ymm3
	vpsubq ymm26, ymm19, ymm9
	vpaddq ymm26, ymm18, ymm26
	vpaddq ymm7, ymm26, ymm2
	vpsllq ymm26, ymm1, 32
	vmovdqu64 ymm25, YMMWORD PTR [r10+96]
	vpandq ymm25, ymm26, ymm25
	vpsllq ymm26, ymm0, 32
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm26, ymm24
	vpsraq ymm26, ymm1, 16
	vpaddq ymm26, ymm24, ymm26
	vpsllq ymm24, ymm8, 32
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm24, ymm23
	vpsrlq ymm24, ymm0, 16
	vpaddq ymm24, ymm23, ymm24
	vpsrlq ymm23, ymm8, 16
	vpsubq ymm22, ymm1, ymm25
	vpaddq ymm22, ymm17, ymm22
	vpsubq ymm21, ymm0, ymm26
	vpaddq ymm31, ymm31, ymm21
	vpsubq ymm21, ymm8, ymm24
	vpaddq ymm30, ymm30, ymm21
	vpaddq ymm25, ymm1, ymm25
	vpaddq ymm2, ymm30, ymm25
	vpsubq ymm30, ymm29, ymm23
	vpaddq ymm29, ymm0, ymm26
	vpaddq ymm3, ymm30, ymm29
	vpaddq ymm30, ymm8, ymm24
	vpaddq ymm4, ymm28, ymm30
	vpaddq ymm5, ymm27, ymm23
	vmovdqa64 ymm0, ymm22
	vmovdqa64 ymm1, ymm31
	ret
	.p2align 6
