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
	vpmadd52luq ymm31, ymm7, ymm9
	vpxorq ymm30, ymm30, ymm30
	vpmadd52huq ymm30, ymm7, ymm9
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm7, ymm10
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm7, ymm10
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm7, ymm11
	vpxorq ymm26, ymm26, ymm26
	vpmadd52huq ymm26, ymm7, ymm11
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm7, ymm12
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm7, ymm12
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm7, ymm13
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm7, ymm13
	vpxorq ymm21, ymm21, ymm21
	vpmadd52luq ymm21, ymm7, ymm14
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm7, ymm14
	vpxorq ymm19, ymm19, ymm19
	vpmadd52luq ymm19, ymm7, ymm15
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm7, ymm15
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm7, ymm8
	vpmadd52luq ymm31, ymm6, ymm10
	vpmadd52huq ymm30, ymm6, ymm10
	vpmadd52luq ymm29, ymm6, ymm11
	vpmadd52huq ymm28, ymm6, ymm11
	vpmadd52luq ymm27, ymm6, ymm12
	vpmadd52huq ymm26, ymm6, ymm12
	vpmadd52luq ymm25, ymm6, ymm13
	vpmadd52huq ymm24, ymm6, ymm13
	vpmadd52luq ymm23, ymm6, ymm14
	vpmadd52huq ymm22, ymm6, ymm14
	vpmadd52luq ymm21, ymm6, ymm15
	vpmadd52huq ymm20, ymm6, ymm15
	vpmadd52huq ymm17, ymm6, ymm9
	vpmadd52luq ymm31, ymm5, ymm11
	vpmadd52huq ymm30, ymm5, ymm11
	vpmadd52luq ymm29, ymm5, ymm12
	vpmadd52huq ymm28, ymm5, ymm12
	vpmadd52luq ymm27, ymm5, ymm13
	vpmadd52huq ymm26, ymm5, ymm13
	vpmadd52luq ymm25, ymm5, ymm14
	vpmadd52huq ymm24, ymm5, ymm14
	vpmadd52luq ymm23, ymm5, ymm15
	vpmadd52huq ymm22, ymm5, ymm15
	vpmadd52huq ymm17, ymm5, ymm10
	vpmadd52luq ymm31, ymm4, ymm12
	vpmadd52huq ymm30, ymm4, ymm12
	vpmadd52luq ymm29, ymm4, ymm13
	vpmadd52huq ymm28, ymm4, ymm13
	vpmadd52luq ymm27, ymm4, ymm14
	vpmadd52huq ymm26, ymm4, ymm14
	vpmadd52luq ymm25, ymm4, ymm15
	vpmadd52huq ymm24, ymm4, ymm15
	vpmadd52huq ymm17, ymm4, ymm11
	vpmadd52luq ymm31, ymm3, ymm13
	vpmadd52huq ymm30, ymm3, ymm13
	vpmadd52luq ymm29, ymm3, ymm14
	vpmadd52huq ymm28, ymm3, ymm14
	vpmadd52luq ymm27, ymm3, ymm15
	vpmadd52huq ymm26, ymm3, ymm15
	vpmadd52huq ymm17, ymm3, ymm12
	vpmadd52luq ymm31, ymm2, ymm14
	vpmadd52huq ymm30, ymm2, ymm14
	vpmadd52luq ymm29, ymm2, ymm15
	vpmadd52huq ymm28, ymm2, ymm15
	vpmadd52huq ymm17, ymm2, ymm13
	vpmadd52luq ymm31, ymm1, ymm15
	vpmadd52huq ymm30, ymm1, ymm15
	vpmadd52huq ymm17, ymm1, ymm14
	vpmadd52huq ymm17, ymm0, ymm15
	vpsllq ymm17, ymm17, 4
	vpaddq ymm31, ymm31, ymm17
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm29, ymm30
	vpsllq ymm29, ymm28, 4
	vpaddq ymm29, ymm27, ymm29
	vpsllq ymm28, ymm26, 4
	vpaddq ymm28, ymm25, ymm28
	vpsllq ymm27, ymm24, 4
	vpaddq ymm27, ymm23, ymm27
	vpsllq ymm26, ymm22, 4
	vpaddq ymm26, ymm21, ymm26
	vpsllq ymm25, ymm20, 4
	vpaddq ymm25, ymm19, ymm25
	vpsllq ymm24, ymm18, 4
	vpsllq ymm23, ymm25, 32
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm23, ymm22
	vpsrlq ymm23, ymm26, 16
	vpaddq ymm23, ymm22, ymm23
	vpsllq ymm22, ymm24, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm22, ymm21
	vpsrlq ymm22, ymm25, 16
	vpaddq ymm22, ymm21, ymm22
	vpsrlq ymm21, ymm24, 16
	vpaddq ymm20, ymm25, ymm23
	vpsubq ymm20, ymm20, ymm21
	vpaddq ymm31, ymm31, ymm20
	vpaddq ymm20, ymm24, ymm22
	vpaddq ymm30, ymm30, ymm20
	vpaddq ymm29, ymm29, ymm21
	vpsllq ymm21, ymm31, 32
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm21, ymm20
	vpsubq ymm21, ymm31, ymm20
	vpaddq ymm20, ymm31, ymm20
	vpsllq ymm19, ymm30, 32
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm19, ymm18
	vpsraq ymm31, ymm31, 16
	vpaddq ymm31, ymm18, ymm31
	vpsubq ymm19, ymm30, ymm31
	vpaddq ymm31, ymm30, ymm31
	vpsllq ymm18, ymm29, 32
	vmovdqu64 ymm17, YMMWORD PTR [r10+96]
	vpandq ymm17, ymm18, ymm17
	vpsrlq ymm30, ymm30, 16
	vpaddq ymm30, ymm17, ymm30
	vpsubq ymm18, ymm29, ymm30
	vpaddq ymm30, ymm29, ymm30
	vpaddq ymm20, ymm18, ymm20
	vpsllq ymm18, ymm28, 32
	vmovdqu64 ymm17, YMMWORD PTR [r10+96]
	vpandq ymm17, ymm18, ymm17
	vpsrlq ymm29, ymm29, 16
	vpaddq ymm29, ymm17, ymm29
	vpsubq ymm18, ymm28, ymm29
	vpaddq ymm29, ymm28, ymm29
	vpaddq ymm31, ymm18, ymm31
	vpsllq ymm18, ymm27, 32
	vmovdqu64 ymm17, YMMWORD PTR [r10+96]
	vpandq ymm17, ymm18, ymm17
	vpsrlq ymm28, ymm28, 16
	vpaddq ymm28, ymm17, ymm28
	vpsubq ymm18, ymm27, ymm28
	vpaddq ymm28, ymm27, ymm28
	vpaddq ymm30, ymm18, ymm30
	vpsllq ymm18, ymm26, 32
	vmovdqu64 ymm17, YMMWORD PTR [r10+96]
	vpandq ymm17, ymm18, ymm17
	vpsrlq ymm27, ymm27, 16
	vpaddq ymm27, ymm17, ymm27
	vpsubq ymm18, ymm26, ymm27
	vpaddq ymm27, ymm26, ymm27
	vpaddq ymm29, ymm18, ymm29
	vpsubq ymm26, ymm25, ymm23
	vpaddq ymm28, ymm26, ymm28
	vpsubq ymm26, ymm24, ymm22
	vpaddq ymm27, ymm26, ymm27
	vpxorq ymm26, ymm26, ymm26
	vpmadd52luq ymm26, ymm4, ymm8
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm4, ymm8
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm5, ymm8
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm5, ymm8
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm6, ymm8
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm6, ymm8
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm7, ymm8
	vpmadd52luq ymm26, ymm3, ymm9
	vpmadd52huq ymm25, ymm3, ymm9
	vpmadd52luq ymm24, ymm4, ymm9
	vpmadd52huq ymm23, ymm4, ymm9
	vpmadd52luq ymm22, ymm5, ymm9
	vpmadd52huq ymm18, ymm5, ymm9
	vpmadd52luq ymm17, ymm6, ymm9
	vpmadd52luq ymm26, ymm2, ymm10
	vpmadd52huq ymm25, ymm2, ymm10
	vpmadd52luq ymm24, ymm3, ymm10
	vpmadd52huq ymm23, ymm3, ymm10
	vpmadd52luq ymm22, ymm4, ymm10
	vpmadd52huq ymm18, ymm4, ymm10
	vpmadd52luq ymm17, ymm5, ymm10
	vpmadd52luq ymm26, ymm1, ymm11
	vpmadd52huq ymm25, ymm1, ymm11
	vpmadd52luq ymm24, ymm2, ymm11
	vpmadd52huq ymm23, ymm2, ymm11
	vpmadd52luq ymm22, ymm3, ymm11
	vpmadd52huq ymm18, ymm3, ymm11
	vpmadd52luq ymm17, ymm4, ymm11
	vpmadd52luq ymm26, ymm0, ymm12
	vpmadd52huq ymm25, ymm0, ymm12
	vpmadd52luq ymm24, ymm1, ymm12
	vpmadd52huq ymm23, ymm1, ymm12
	vpmadd52luq ymm22, ymm2, ymm12
	vpmadd52huq ymm18, ymm2, ymm12
	vpmadd52luq ymm17, ymm3, ymm12
	vpmadd52luq ymm24, ymm0, ymm13
	vpmadd52huq ymm23, ymm0, ymm13
	vpmadd52luq ymm22, ymm1, ymm13
	vpmadd52huq ymm18, ymm1, ymm13
	vpmadd52luq ymm17, ymm2, ymm13
	vpmadd52luq ymm22, ymm0, ymm14
	vpmadd52huq ymm18, ymm0, ymm14
	vpmadd52luq ymm17, ymm1, ymm14
	vpmadd52luq ymm17, ymm0, ymm15
	vpsllq ymm25, ymm25, 4
	vpaddq ymm25, ymm24, ymm25
	vpaddq ymm5, ymm25, ymm29
	vpsllq ymm29, ymm23, 4
	vpaddq ymm29, ymm22, ymm29
	vpaddq ymm6, ymm29, ymm28
	vpsllq ymm29, ymm18, 4
	vpaddq ymm29, ymm17, ymm29
	vpaddq ymm7, ymm29, ymm27
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm0, ymm8
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm0, ymm8
	vpxorq ymm27, ymm27, ymm27
	vpmadd52luq ymm27, ymm1, ymm8
	vpxorq ymm25, ymm25, ymm25
	vpmadd52huq ymm25, ymm1, ymm8
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm2, ymm8
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm2, ymm8
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm3, ymm8
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm3, ymm8
	vpmadd52luq ymm27, ymm0, ymm9
	vpmadd52huq ymm25, ymm0, ymm9
	vpmadd52luq ymm24, ymm1, ymm9
	vpmadd52huq ymm23, ymm1, ymm9
	vpmadd52luq ymm22, ymm2, ymm9
	vpmadd52huq ymm18, ymm2, ymm9
	vpmadd52luq ymm24, ymm0, ymm10
	vpmadd52huq ymm23, ymm0, ymm10
	vpmadd52luq ymm22, ymm1, ymm10
	vpmadd52huq ymm18, ymm1, ymm10
	vpmadd52luq ymm22, ymm0, ymm11
	vpmadd52huq ymm18, ymm0, ymm11
	vpaddq ymm0, ymm29, ymm21
	vpsllq ymm29, ymm28, 4
	vpaddq ymm29, ymm27, ymm29
	vpaddq ymm1, ymm29, ymm19
	vpsllq ymm29, ymm25, 4
	vpaddq ymm29, ymm24, ymm29
	vpaddq ymm2, ymm29, ymm20
	vpsllq ymm29, ymm23, 4
	vpaddq ymm29, ymm22, ymm29
	vpaddq ymm3, ymm29, ymm31
	vpsllq ymm31, ymm18, 4
	vpaddq ymm31, ymm26, ymm31
	vpaddq ymm4, ymm31, ymm30
	ret
	.p2align 6
