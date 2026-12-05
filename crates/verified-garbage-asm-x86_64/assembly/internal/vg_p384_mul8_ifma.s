// The functions of `src/internal/vg_p384_mul8_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul8_ifma:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm0, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm1, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm2, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm3, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+32]
	vpaddq zmm27, zmm4, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+32]
	vpaddq zmm26, zmm5, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm6, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+32]
	vpaddq zmm24, zmm7, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+96]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vbroadcasti64x4 zmm0, YMMWORD PTR [r10+96]
	vpandq zmm0, zmm31, zmm0
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm30, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm29, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+96]
	vpandq zmm22, zmm28, zmm22
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm27, zmm20
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+96]
	vpandq zmm19, zmm26, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+96]
	vpandq zmm18, zmm25, zmm18
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 48
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 48
	vpsrlq zmm27, zmm27, 48
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm1, zmm24, zmm31
	vpaddq zmm2, zmm23, zmm30
	vpaddq zmm3, zmm22, zmm29
	vpaddq zmm4, zmm20, zmm28
	vpaddq zmm5, zmm19, zmm27
	vpaddq zmm6, zmm18, zmm26
	vpaddq zmm7, zmm21, zmm25
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm8, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm9, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm10, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+32]
	vpaddq zmm28, zmm11, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+32]
	vpaddq zmm27, zmm12, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+32]
	vpaddq zmm26, zmm13, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+32]
	vpaddq zmm25, zmm14, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+32]
	vpaddq zmm24, zmm15, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+96]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+96]
	vpandq zmm8, zmm31, zmm8
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm30, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm29, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+96]
	vpandq zmm22, zmm28, zmm22
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+96]
	vpandq zmm20, zmm27, zmm20
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+96]
	vpandq zmm19, zmm26, zmm19
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+96]
	vpandq zmm18, zmm25, zmm18
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 48
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 48
	vpsrlq zmm27, zmm27, 48
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm9, zmm24, zmm31
	vpaddq zmm10, zmm23, zmm30
	vpaddq zmm11, zmm22, zmm29
	vpaddq zmm12, zmm20, zmm28
	vpaddq zmm13, zmm19, zmm27
	vpaddq zmm14, zmm18, zmm26
	vpaddq zmm15, zmm21, zmm25
	vpxorq zmm31, zmm31, zmm31
	vpmadd52luq zmm31, zmm0, zmm8
	vpxorq zmm30, zmm30, zmm30
	vpmadd52huq zmm30, zmm0, zmm8
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm0, zmm9
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm0, zmm9
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm0, zmm10
	vpxorq zmm26, zmm26, zmm26
	vpmadd52huq zmm26, zmm0, zmm10
	vpxorq zmm25, zmm25, zmm25
	vpmadd52luq zmm25, zmm0, zmm11
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm11
	vpxorq zmm23, zmm23, zmm23
	vpmadd52luq zmm23, zmm0, zmm12
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm0, zmm12
	vpxorq zmm21, zmm21, zmm21
	vpmadd52luq zmm21, zmm0, zmm13
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm13
	vpxorq zmm19, zmm19, zmm19
	vpmadd52luq zmm19, zmm0, zmm14
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm0, zmm14
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm0, zmm15
	vpxorq zmm16, zmm16, zmm16
	vpmadd52huq zmm16, zmm0, zmm15
	vpmadd52luq zmm29, zmm1, zmm8
	vpmadd52huq zmm28, zmm1, zmm8
	vpmadd52luq zmm27, zmm1, zmm9
	vpmadd52huq zmm26, zmm1, zmm9
	vpmadd52luq zmm25, zmm1, zmm10
	vpmadd52huq zmm24, zmm1, zmm10
	vpmadd52luq zmm23, zmm1, zmm11
	vpmadd52huq zmm22, zmm1, zmm11
	vpmadd52luq zmm21, zmm1, zmm12
	vpmadd52huq zmm20, zmm1, zmm12
	vpmadd52luq zmm19, zmm1, zmm13
	vpmadd52huq zmm18, zmm1, zmm13
	vpmadd52luq zmm17, zmm1, zmm14
	vpmadd52huq zmm16, zmm1, zmm14
	vpxorq zmm0, zmm0, zmm0
	vpmadd52luq zmm0, zmm1, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm31
	vpxorq zmm31, zmm31, zmm31
	vpmadd52huq zmm31, zmm1, zmm15
	vpsllq zmm30, zmm30, 4
	vpaddq zmm30, zmm29, zmm30
	vpmadd52luq zmm27, zmm2, zmm8
	vpmadd52huq zmm26, zmm2, zmm8
	vpmadd52luq zmm25, zmm2, zmm9
	vpmadd52huq zmm24, zmm2, zmm9
	vpmadd52luq zmm23, zmm2, zmm10
	vpmadd52huq zmm22, zmm2, zmm10
	vpmadd52luq zmm21, zmm2, zmm11
	vpmadd52huq zmm20, zmm2, zmm11
	vpmadd52luq zmm19, zmm2, zmm12
	vpmadd52huq zmm18, zmm2, zmm12
	vpmadd52luq zmm17, zmm2, zmm13
	vpmadd52huq zmm16, zmm2, zmm13
	vpmadd52luq zmm0, zmm2, zmm14
	vpmadd52huq zmm31, zmm2, zmm14
	vpxorq zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm2, zmm15
	vpxorq zmm1, zmm1, zmm1
	vpmadd52huq zmm1, zmm2, zmm15
	vpsllq zmm28, zmm28, 4
	vpaddq zmm28, zmm27, zmm28
	vpmadd52luq zmm25, zmm3, zmm8
	vpmadd52huq zmm24, zmm3, zmm8
	vpmadd52luq zmm23, zmm3, zmm9
	vpmadd52huq zmm22, zmm3, zmm9
	vpmadd52luq zmm21, zmm3, zmm10
	vpmadd52huq zmm20, zmm3, zmm10
	vpmadd52luq zmm19, zmm3, zmm11
	vpmadd52huq zmm18, zmm3, zmm11
	vpmadd52luq zmm17, zmm3, zmm12
	vpmadd52huq zmm16, zmm3, zmm12
	vpmadd52luq zmm0, zmm3, zmm13
	vpmadd52huq zmm31, zmm3, zmm13
	vpmadd52luq zmm29, zmm3, zmm14
	vpmadd52huq zmm1, zmm3, zmm14
	vpxorq zmm27, zmm27, zmm27
	vpmadd52luq zmm27, zmm3, zmm15
	vpxorq zmm2, zmm2, zmm2
	vpmadd52huq zmm2, zmm3, zmm15
	vpsllq zmm26, zmm26, 4
	vpaddq zmm26, zmm25, zmm26
	vpmadd52luq zmm23, zmm4, zmm8
	vpmadd52huq zmm22, zmm4, zmm8
	vpmadd52luq zmm21, zmm4, zmm9
	vpmadd52huq zmm20, zmm4, zmm9
	vpmadd52luq zmm19, zmm4, zmm10
	vpmadd52huq zmm18, zmm4, zmm10
	vpmadd52luq zmm17, zmm4, zmm11
	vpmadd52huq zmm16, zmm4, zmm11
	vpmadd52luq zmm0, zmm4, zmm12
	vpmadd52huq zmm31, zmm4, zmm12
	vpmadd52luq zmm29, zmm4, zmm13
	vpmadd52huq zmm1, zmm4, zmm13
	vpmadd52luq zmm27, zmm4, zmm14
	vpmadd52huq zmm2, zmm4, zmm14
	vpxorq zmm25, zmm25, zmm25
	vpmadd52luq zmm25, zmm4, zmm15
	vpxorq zmm3, zmm3, zmm3
	vpmadd52huq zmm3, zmm4, zmm15
	vpsllq zmm24, zmm24, 4
	vpaddq zmm24, zmm23, zmm24
	vpmadd52luq zmm21, zmm5, zmm8
	vpmadd52huq zmm20, zmm5, zmm8
	vpmadd52luq zmm19, zmm5, zmm9
	vpmadd52huq zmm18, zmm5, zmm9
	vpmadd52luq zmm17, zmm5, zmm10
	vpmadd52huq zmm16, zmm5, zmm10
	vpmadd52luq zmm0, zmm5, zmm11
	vpmadd52huq zmm31, zmm5, zmm11
	vpmadd52luq zmm29, zmm5, zmm12
	vpmadd52huq zmm1, zmm5, zmm12
	vpmadd52luq zmm27, zmm5, zmm13
	vpmadd52huq zmm2, zmm5, zmm13
	vpmadd52luq zmm25, zmm5, zmm14
	vpmadd52huq zmm3, zmm5, zmm14
	vpxorq zmm23, zmm23, zmm23
	vpmadd52luq zmm23, zmm5, zmm15
	vpxorq zmm4, zmm4, zmm4
	vpmadd52huq zmm4, zmm5, zmm15
	vpsllq zmm22, zmm22, 4
	vpaddq zmm22, zmm21, zmm22
	vpmadd52luq zmm19, zmm6, zmm8
	vpmadd52huq zmm18, zmm6, zmm8
	vpmadd52luq zmm17, zmm6, zmm9
	vpmadd52huq zmm16, zmm6, zmm9
	vpmadd52luq zmm0, zmm6, zmm10
	vpmadd52huq zmm31, zmm6, zmm10
	vpmadd52luq zmm29, zmm6, zmm11
	vpmadd52huq zmm1, zmm6, zmm11
	vpmadd52luq zmm27, zmm6, zmm12
	vpmadd52huq zmm2, zmm6, zmm12
	vpmadd52luq zmm25, zmm6, zmm13
	vpmadd52huq zmm3, zmm6, zmm13
	vpmadd52luq zmm23, zmm6, zmm14
	vpmadd52huq zmm4, zmm6, zmm14
	vpxorq zmm21, zmm21, zmm21
	vpmadd52luq zmm21, zmm6, zmm15
	vpxorq zmm5, zmm5, zmm5
	vpmadd52huq zmm5, zmm6, zmm15
	vpsllq zmm20, zmm20, 4
	vpaddq zmm20, zmm19, zmm20
	vpmadd52luq zmm17, zmm7, zmm8
	vpmadd52huq zmm16, zmm7, zmm8
	vpmadd52luq zmm0, zmm7, zmm9
	vpmadd52huq zmm31, zmm7, zmm9
	vpmadd52luq zmm29, zmm7, zmm10
	vpmadd52huq zmm1, zmm7, zmm10
	vpmadd52luq zmm27, zmm7, zmm11
	vpmadd52huq zmm2, zmm7, zmm11
	vpmadd52luq zmm25, zmm7, zmm12
	vpmadd52huq zmm3, zmm7, zmm12
	vpmadd52luq zmm23, zmm7, zmm13
	vpmadd52huq zmm4, zmm7, zmm13
	vpmadd52luq zmm21, zmm7, zmm14
	vpmadd52huq zmm5, zmm7, zmm14
	vpxorq zmm19, zmm19, zmm19
	vpmadd52luq zmm19, zmm7, zmm15
	vpxorq zmm14, zmm14, zmm14
	vpmadd52huq zmm14, zmm7, zmm15
	vpsllq zmm18, zmm18, 4
	vpaddq zmm18, zmm17, zmm18
	vpsllq zmm17, zmm16, 4
	vpaddq zmm17, zmm0, zmm17
	vpsllq zmm31, zmm31, 4
	vpaddq zmm31, zmm29, zmm31
	vpsllq zmm29, zmm1, 4
	vpaddq zmm29, zmm27, zmm29
	vpsllq zmm27, zmm2, 4
	vpaddq zmm27, zmm25, zmm27
	vpsllq zmm25, zmm3, 4
	vpaddq zmm25, zmm23, zmm25
	vpsllq zmm23, zmm4, 4
	vpaddq zmm23, zmm21, zmm23
	vpsllq zmm21, zmm5, 4
	vpaddq zmm21, zmm19, zmm21
	vpsllq zmm19, zmm14, 4
	vpsllq zmm16, zmm17, 32
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10+96]
	vpandq zmm15, zmm16, zmm15
	vpsllq zmm16, zmm31, 32
	vbroadcasti64x4 zmm14, YMMWORD PTR [r10+96]
	vpandq zmm14, zmm16, zmm14
	vpsrlq zmm16, zmm17, 16
	vpaddq zmm16, zmm14, zmm16
	vpsllq zmm14, zmm29, 32
	vbroadcasti64x4 zmm13, YMMWORD PTR [r10+96]
	vpandq zmm13, zmm14, zmm13
	vpsrlq zmm14, zmm31, 16
	vpaddq zmm14, zmm13, zmm14
	vpsllq zmm13, zmm27, 32
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+96]
	vpandq zmm12, zmm13, zmm12
	vpsrlq zmm13, zmm29, 16
	vpaddq zmm13, zmm12, zmm13
	vpsllq zmm12, zmm25, 32
	vbroadcasti64x4 zmm11, YMMWORD PTR [r10+96]
	vpandq zmm11, zmm12, zmm11
	vpsrlq zmm12, zmm27, 16
	vpaddq zmm12, zmm11, zmm12
	vpsllq zmm11, zmm23, 32
	vbroadcasti64x4 zmm10, YMMWORD PTR [r10+96]
	vpandq zmm10, zmm11, zmm10
	vpsrlq zmm11, zmm25, 16
	vpaddq zmm11, zmm10, zmm11
	vpsllq zmm10, zmm21, 32
	vbroadcasti64x4 zmm9, YMMWORD PTR [r10+96]
	vpandq zmm9, zmm10, zmm9
	vpsrlq zmm10, zmm23, 16
	vpaddq zmm10, zmm9, zmm10
	vpsllq zmm9, zmm19, 32
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+96]
	vpandq zmm8, zmm9, zmm8
	vpsrlq zmm9, zmm21, 16
	vpaddq zmm9, zmm8, zmm9
	vpsrlq zmm8, zmm19, 16
	vpaddq zmm7, zmm17, zmm15
	vpaddq zmm6, zmm31, zmm16
	vpaddq zmm5, zmm29, zmm14
	vpaddq zmm4, zmm27, zmm13
	vpaddq zmm3, zmm25, zmm12
	vpaddq zmm2, zmm23, zmm11
	vpaddq zmm1, zmm21, zmm10
	vpaddq zmm0, zmm19, zmm9
	vpsubq zmm1, zmm1, zmm8
	vpsubq zmm17, zmm17, zmm15
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+6208]
	vpaddq zmm17, zmm15, zmm17
	vpsubq zmm31, zmm31, zmm16
	vpaddq zmm31, zmm30, zmm31
	vpsubq zmm30, zmm29, zmm14
	vpaddq zmm30, zmm28, zmm30
	vpaddq zmm30, zmm30, zmm7
	vpsubq zmm29, zmm27, zmm13
	vpaddq zmm29, zmm26, zmm29
	vpaddq zmm29, zmm29, zmm6
	vpsubq zmm28, zmm25, zmm12
	vpaddq zmm28, zmm24, zmm28
	vpaddq zmm28, zmm28, zmm5
	vpsubq zmm27, zmm23, zmm11
	vpaddq zmm27, zmm22, zmm27
	vpaddq zmm27, zmm27, zmm4
	vpsubq zmm26, zmm21, zmm10
	vpaddq zmm26, zmm20, zmm26
	vpaddq zmm6, zmm26, zmm3
	vpsubq zmm26, zmm19, zmm9
	vpaddq zmm26, zmm18, zmm26
	vpaddq zmm7, zmm26, zmm2
	vpsllq zmm26, zmm1, 32
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+96]
	vpandq zmm25, zmm26, zmm25
	vpsllq zmm26, zmm0, 32
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+96]
	vpandq zmm24, zmm26, zmm24
	vpsraq zmm26, zmm1, 16
	vpaddq zmm26, zmm24, zmm26
	vpsllq zmm24, zmm8, 32
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+96]
	vpandq zmm23, zmm24, zmm23
	vpsrlq zmm24, zmm0, 16
	vpaddq zmm24, zmm23, zmm24
	vpsrlq zmm23, zmm8, 16
	vpsubq zmm22, zmm1, zmm25
	vpaddq zmm22, zmm17, zmm22
	vpsubq zmm21, zmm0, zmm26
	vpaddq zmm31, zmm31, zmm21
	vpsubq zmm21, zmm8, zmm24
	vpaddq zmm30, zmm30, zmm21
	vpaddq zmm25, zmm1, zmm25
	vpaddq zmm2, zmm30, zmm25
	vpsubq zmm30, zmm29, zmm23
	vpaddq zmm29, zmm0, zmm26
	vpaddq zmm3, zmm30, zmm29
	vpaddq zmm30, zmm8, zmm24
	vpaddq zmm4, zmm28, zmm30
	vpaddq zmm5, zmm27, zmm23
	vmovdqa64 zmm0, zmm22
	vmovdqa64 zmm1, zmm31
	ret
	.p2align 6
