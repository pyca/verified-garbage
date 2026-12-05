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
	vpaddq ymm31, ymm0, ymm0
	vpaddq ymm30, ymm1, ymm1
	vpaddq ymm29, ymm2, ymm2
	vpaddq ymm28, ymm3, ymm3
	vpaddq ymm27, ymm4, ymm4
	vpaddq ymm26, ymm5, ymm5
	vpaddq ymm25, ymm6, ymm6
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm4, ymm4
	vpxorq ymm23, ymm23, ymm23
	vpmadd52huq ymm23, ymm4, ymm4
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm27, ymm5
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm27, ymm5
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm5, ymm5
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm5, ymm5
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm26, ymm6
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm26, ymm6
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm6, ymm6
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm6, ymm6
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm25, ymm7
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm25, ymm7
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm7, ymm7
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm12, ymm7, ymm7
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm28, ymm4
	vpmadd52luq ymm24, ymm28, ymm5
	vpmadd52huq ymm23, ymm28, ymm5
	vpmadd52luq ymm22, ymm28, ymm6
	vpmadd52huq ymm21, ymm28, ymm6
	vpmadd52luq ymm20, ymm27, ymm6
	vpmadd52huq ymm19, ymm27, ymm6
	vpmadd52luq ymm18, ymm27, ymm7
	vpmadd52huq ymm17, ymm27, ymm7
	vpmadd52luq ymm16, ymm26, ymm7
	vpmadd52huq ymm15, ymm26, ymm7
	vpmadd52huq ymm11, ymm29, ymm5
	vpmadd52luq ymm24, ymm29, ymm6
	vpmadd52huq ymm23, ymm29, ymm6
	vpmadd52luq ymm22, ymm29, ymm7
	vpmadd52huq ymm21, ymm29, ymm7
	vpmadd52luq ymm20, ymm28, ymm7
	vpmadd52huq ymm19, ymm28, ymm7
	vpmadd52huq ymm11, ymm30, ymm6
	vpmadd52luq ymm24, ymm30, ymm7
	vpmadd52huq ymm23, ymm30, ymm7
	vpmadd52huq ymm11, ymm31, ymm7
	vpsllq ymm27, ymm11, 4
	vpaddq ymm27, ymm24, ymm27
	vpsllq ymm26, ymm23, 4
	vpaddq ymm26, ymm22, ymm26
	vpsllq ymm24, ymm21, 4
	vpaddq ymm24, ymm20, ymm24
	vpsllq ymm23, ymm19, 4
	vpaddq ymm23, ymm18, ymm23
	vpsllq ymm22, ymm17, 4
	vpaddq ymm22, ymm16, ymm22
	vpsllq ymm21, ymm15, 4
	vpaddq ymm21, ymm14, ymm21
	vpsllq ymm20, ymm13, 4
	vpaddq ymm25, ymm25, ymm20
	vpsllq ymm20, ymm12, 4
	vpsllq ymm19, ymm25, 32
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm19, ymm18
	vpsrlq ymm19, ymm21, 16
	vpaddq ymm19, ymm18, ymm19
	vpsllq ymm18, ymm20, 32
	vmovdqu64 ymm17, YMMWORD PTR [r10+96]
	vpandq ymm17, ymm18, ymm17
	vpsrlq ymm18, ymm25, 16
	vpaddq ymm18, ymm17, ymm18
	vpsrlq ymm17, ymm20, 16
	vpaddq ymm16, ymm25, ymm19
	vpsubq ymm16, ymm16, ymm17
	vpaddq ymm27, ymm27, ymm16
	vpaddq ymm16, ymm20, ymm18
	vpaddq ymm26, ymm26, ymm16
	vpaddq ymm24, ymm24, ymm17
	vpsllq ymm17, ymm27, 32
	vmovdqu64 ymm16, YMMWORD PTR [r10+96]
	vpandq ymm16, ymm17, ymm16
	vpsubq ymm17, ymm27, ymm16
	vpaddq ymm16, ymm27, ymm16
	vpsllq ymm15, ymm26, 32
	vmovdqu64 ymm14, YMMWORD PTR [r10+96]
	vpandq ymm14, ymm15, ymm14
	vpsraq ymm27, ymm27, 16
	vpaddq ymm27, ymm14, ymm27
	vpsubq ymm15, ymm26, ymm27
	vpaddq ymm27, ymm26, ymm27
	vpsllq ymm14, ymm24, 32
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm14, ymm13
	vpsrlq ymm26, ymm26, 16
	vpaddq ymm26, ymm13, ymm26
	vpsubq ymm14, ymm24, ymm26
	vpaddq ymm26, ymm24, ymm26
	vpaddq ymm16, ymm14, ymm16
	vpsllq ymm14, ymm23, 32
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm14, ymm13
	vpsrlq ymm24, ymm24, 16
	vpaddq ymm24, ymm13, ymm24
	vpsubq ymm14, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm24
	vpaddq ymm27, ymm14, ymm27
	vpsllq ymm14, ymm22, 32
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm14, ymm13
	vpsrlq ymm23, ymm23, 16
	vpaddq ymm23, ymm13, ymm23
	vpsubq ymm14, ymm22, ymm23
	vpaddq ymm23, ymm22, ymm23
	vpaddq ymm26, ymm14, ymm26
	vpsllq ymm14, ymm21, 32
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm14, ymm13
	vpsrlq ymm22, ymm22, 16
	vpaddq ymm22, ymm13, ymm22
	vpsubq ymm14, ymm21, ymm22
	vpaddq ymm22, ymm21, ymm22
	vpaddq ymm24, ymm14, ymm24
	vpsubq ymm25, ymm25, ymm19
	vpaddq ymm25, ymm25, ymm23
	vpsubq ymm23, ymm20, ymm18
	vpaddq ymm23, ymm23, ymm22
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm2, ymm2
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm2, ymm2
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm29, ymm3
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm29, ymm3
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm3, ymm3
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm3, ymm3
	vpxorq ymm13, ymm13, ymm13
	vpmadd52luq ymm13, ymm28, ymm4
	vpmadd52luq ymm22, ymm30, ymm3
	vpmadd52huq ymm21, ymm30, ymm3
	vpmadd52luq ymm20, ymm30, ymm4
	vpmadd52huq ymm19, ymm30, ymm4
	vpmadd52luq ymm18, ymm29, ymm4
	vpmadd52huq ymm14, ymm29, ymm4
	vpmadd52luq ymm13, ymm29, ymm5
	vpmadd52luq ymm22, ymm31, ymm4
	vpmadd52huq ymm21, ymm31, ymm4
	vpmadd52luq ymm20, ymm31, ymm5
	vpmadd52huq ymm19, ymm31, ymm5
	vpmadd52luq ymm18, ymm30, ymm5
	vpmadd52huq ymm14, ymm30, ymm5
	vpmadd52luq ymm13, ymm30, ymm6
	vpmadd52luq ymm18, ymm31, ymm6
	vpmadd52huq ymm14, ymm31, ymm6
	vpmadd52luq ymm13, ymm31, ymm7
	vpsllq ymm29, ymm21, 4
	vpaddq ymm29, ymm20, ymm29
	vpaddq ymm5, ymm29, ymm24
	vpsllq ymm29, ymm19, 4
	vpaddq ymm29, ymm18, ymm29
	vpaddq ymm6, ymm29, ymm25
	vpsllq ymm29, ymm14, 4
	vpaddq ymm29, ymm13, ymm29
	vpaddq ymm7, ymm29, ymm23
	vpxorq ymm29, ymm29, ymm29
	vpmadd52luq ymm29, ymm0, ymm0
	vpxorq ymm28, ymm28, ymm28
	vpmadd52huq ymm28, ymm0, ymm0
	vpxorq ymm25, ymm25, ymm25
	vpmadd52luq ymm25, ymm31, ymm1
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm31, ymm1
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm1, ymm1
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm1, ymm1
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm30, ymm2
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm30, ymm2
	vpmadd52luq ymm23, ymm31, ymm2
	vpmadd52huq ymm21, ymm31, ymm2
	vpmadd52luq ymm20, ymm31, ymm3
	vpmadd52huq ymm19, ymm31, ymm3
	vpaddq ymm0, ymm29, ymm17
	vpsllq ymm31, ymm28, 4
	vpaddq ymm31, ymm25, ymm31
	vpaddq ymm1, ymm31, ymm15
	vpsllq ymm31, ymm24, 4
	vpaddq ymm31, ymm23, ymm31
	vpaddq ymm2, ymm31, ymm16
	vpsllq ymm31, ymm21, 4
	vpaddq ymm31, ymm20, ymm31
	vpaddq ymm3, ymm31, ymm27
	vpsllq ymm31, ymm19, 4
	vpaddq ymm31, ymm22, ymm31
	vpaddq ymm4, ymm31, ymm26
	ret
	.p2align 6
