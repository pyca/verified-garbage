.intel_syntax noprefix
.text
.globl vg_p384_sqr4_ifma
.p2align 5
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
.globl vg_p384_mul4_ifma
.p2align 5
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
.globl vg_p521_sqr4_ifma
.p2align 5
vg_p521_sqr4_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm7, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10]
	vpaddq ymm23, ymm8, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+32]
	vpaddq ymm22, ymm9, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm10, ymm21
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm31, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+64]
	vpandq ymm19, ymm30, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm29, ymm18
	vmovdqu64 ymm17, YMMWORD PTR [r10+64]
	vpandq ymm17, ymm28, ymm17
	vmovdqu64 ymm16, YMMWORD PTR [r10+64]
	vpandq ymm16, ymm27, ymm16
	vmovdqu64 ymm15, YMMWORD PTR [r10+96]
	vpandq ymm15, ymm26, ymm15
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+64]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+96]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm10, YMMWORD PTR [r10+64]
	vpandq ymm10, ymm21, ymm10
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 47
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 47
	vpsrlq ymm27, ymm27, 47
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 47
	vpsrlq ymm23, ymm23, 48
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 47
	vpaddq ymm0, ymm20, ymm21
	vpaddq ymm1, ymm19, ymm31
	vpaddq ymm2, ymm18, ymm30
	vpaddq ymm3, ymm17, ymm29
	vpaddq ymm4, ymm16, ymm28
	vpaddq ymm5, ymm15, ymm27
	vpaddq ymm6, ymm14, ymm26
	vpaddq ymm7, ymm13, ymm25
	vpaddq ymm8, ymm12, ymm24
	vpaddq ymm9, ymm11, ymm23
	vpaddq ymm10, ymm10, ymm22
	vpaddq ymm31, ymm0, ymm0
	vpaddq ymm30, ymm1, ymm1
	vpaddq ymm29, ymm2, ymm2
	vpaddq ymm28, ymm3, ymm3
	vpaddq ymm27, ymm4, ymm4
	vpaddq ymm26, ymm5, ymm5
	vpaddq ymm25, ymm6, ymm6
	vpaddq ymm24, ymm7, ymm7
	vpaddq ymm23, ymm8, ymm8
	vpaddq ymm22, ymm9, ymm9
	vpaddq ymm21, ymm10, ymm10
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm0
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm0, ymm0
	vpmadd52luq ymm20, ymm30, ymm21
	vpmadd52huq ymm19, ymm30, ymm21
	vpmadd52luq ymm20, ymm29, ymm22
	vpmadd52huq ymm19, ymm29, ymm22
	vpmadd52luq ymm20, ymm28, ymm23
	vpmadd52huq ymm19, ymm28, ymm23
	vpmadd52luq ymm20, ymm27, ymm24
	vpmadd52huq ymm19, ymm27, ymm24
	vpmadd52luq ymm20, ymm26, ymm25
	vpmadd52huq ymm19, ymm26, ymm25
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm31, ymm1
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm31, ymm1
	vpmadd52luq ymm18, ymm29, ymm10
	vpmadd52huq ymm17, ymm29, ymm10
	vpmadd52luq ymm18, ymm28, ymm22
	vpmadd52huq ymm17, ymm28, ymm22
	vpmadd52luq ymm18, ymm27, ymm8
	vpmadd52huq ymm17, ymm27, ymm8
	vpmadd52luq ymm18, ymm26, ymm7
	vpmadd52huq ymm17, ymm26, ymm7
	vpmadd52luq ymm18, ymm25, ymm6
	vpmadd52huq ymm17, ymm25, ymm6
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm31, ymm2
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm31, ymm2
	vpmadd52luq ymm16, ymm30, ymm1
	vpmadd52huq ymm15, ymm30, ymm1
	vpmadd52luq ymm16, ymm28, ymm21
	vpmadd52huq ymm15, ymm28, ymm21
	vpmadd52luq ymm16, ymm27, ymm22
	vpmadd52huq ymm15, ymm27, ymm22
	vpmadd52luq ymm16, ymm26, ymm8
	vpmadd52huq ymm15, ymm26, ymm8
	vpmadd52luq ymm16, ymm25, ymm24
	vpmadd52huq ymm15, ymm25, ymm24
	vpxorq ymm14, ymm14, ymm14
	vpmadd52luq ymm14, ymm31, ymm3
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm31, ymm3
	vpmadd52luq ymm14, ymm30, ymm2
	vpmadd52huq ymm13, ymm30, ymm2
	vpmadd52luq ymm14, ymm27, ymm10
	vpmadd52huq ymm13, ymm27, ymm10
	vpmadd52luq ymm14, ymm26, ymm9
	vpmadd52huq ymm13, ymm26, ymm9
	vpmadd52luq ymm14, ymm25, ymm8
	vpmadd52huq ymm13, ymm25, ymm8
	vpmadd52luq ymm14, ymm7, ymm7
	vpmadd52huq ymm13, ymm7, ymm7
	vpxorq ymm12, ymm12, ymm12
	vpmadd52luq ymm12, ymm31, ymm4
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm31, ymm4
	vpmadd52luq ymm12, ymm30, ymm28
	vpmadd52huq ymm11, ymm30, ymm28
	vpmadd52luq ymm12, ymm2, ymm2
	vpmadd52huq ymm11, ymm2, ymm2
	vpmadd52luq ymm12, ymm26, ymm10
	vpmadd52huq ymm11, ymm26, ymm10
	vpmadd52luq ymm12, ymm25, ymm22
	vpmadd52huq ymm11, ymm25, ymm22
	vpmadd52luq ymm12, ymm24, ymm8
	vpmadd52huq ymm11, ymm24, ymm8
	vpxorq ymm2, ymm2, ymm2
	vpmadd52luq ymm2, ymm31, ymm5
	vpxorq ymm1, ymm1, ymm1
	vpmadd52huq ymm1, ymm31, ymm5
	vpmadd52luq ymm2, ymm30, ymm27
	vpmadd52huq ymm1, ymm30, ymm27
	vpmadd52luq ymm2, ymm29, ymm28
	vpmadd52huq ymm1, ymm29, ymm28
	vpmadd52luq ymm2, ymm25, ymm21
	vpmadd52huq ymm1, ymm25, ymm21
	vpmadd52luq ymm2, ymm24, ymm22
	vpmadd52huq ymm1, ymm24, ymm22
	vpmadd52luq ymm2, ymm8, ymm8
	vpmadd52huq ymm1, ymm8, ymm8
	vpxorq ymm0, ymm0, ymm0
	vpmadd52luq ymm0, ymm31, ymm6
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm1
	vpxorq ymm1, ymm1, ymm1
	vpmadd52huq ymm1, ymm31, ymm6
	vpmadd52luq ymm0, ymm30, ymm5
	vpmadd52huq ymm1, ymm30, ymm5
	vpmadd52luq ymm0, ymm29, ymm4
	vpmadd52huq ymm1, ymm29, ymm4
	vpmadd52luq ymm0, ymm28, ymm3
	vpmadd52huq ymm1, ymm28, ymm3
	vpmadd52luq ymm0, ymm24, ymm10
	vpmadd52huq ymm1, ymm24, ymm10
	vpmadd52luq ymm0, ymm23, ymm9
	vpmadd52huq ymm1, ymm23, ymm9
	vpxorq ymm6, ymm6, ymm6
	vpmadd52luq ymm6, ymm31, ymm7
	vpxorq ymm3, ymm3, ymm3
	vpmadd52huq ymm3, ymm31, ymm7
	vpmadd52luq ymm6, ymm30, ymm25
	vpmadd52huq ymm3, ymm30, ymm25
	vpmadd52luq ymm6, ymm29, ymm5
	vpmadd52huq ymm3, ymm29, ymm5
	vpmadd52luq ymm6, ymm28, ymm27
	vpmadd52huq ymm3, ymm28, ymm27
	vpmadd52luq ymm6, ymm23, ymm10
	vpmadd52huq ymm3, ymm23, ymm10
	vpmadd52luq ymm6, ymm22, ymm9
	vpmadd52huq ymm3, ymm22, ymm9
	vpxorq ymm23, ymm23, ymm23
	vpmadd52luq ymm23, ymm31, ymm8
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm3
	vpxorq ymm3, ymm3, ymm3
	vpmadd52huq ymm3, ymm31, ymm8
	vpmadd52luq ymm23, ymm30, ymm24
	vpmadd52huq ymm3, ymm30, ymm24
	vpmadd52luq ymm23, ymm29, ymm25
	vpmadd52huq ymm3, ymm29, ymm25
	vpmadd52luq ymm23, ymm28, ymm26
	vpmadd52huq ymm3, ymm28, ymm26
	vpmadd52luq ymm23, ymm27, ymm4
	vpmadd52huq ymm3, ymm27, ymm4
	vpmadd52luq ymm23, ymm22, ymm21
	vpmadd52huq ymm3, ymm22, ymm21
	vpxorq ymm26, ymm26, ymm26
	vpmadd52luq ymm26, ymm31, ymm9
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm31, ymm9
	vpmadd52luq ymm26, ymm30, ymm8
	vpmadd52huq ymm21, ymm30, ymm8
	vpmadd52luq ymm26, ymm29, ymm7
	vpmadd52huq ymm21, ymm29, ymm7
	vpmadd52luq ymm26, ymm28, ymm25
	vpmadd52huq ymm21, ymm28, ymm25
	vpmadd52luq ymm26, ymm27, ymm5
	vpmadd52huq ymm21, ymm27, ymm5
	vpmadd52luq ymm26, ymm10, ymm10
	vpmadd52huq ymm21, ymm10, ymm10
	vpxorq ymm9, ymm9, ymm9
	vpmadd52luq ymm9, ymm31, ymm10
	vpxorq ymm7, ymm7, ymm7
	vpmadd52huq ymm7, ymm31, ymm10
	vpmadd52luq ymm9, ymm30, ymm22
	vpmadd52huq ymm7, ymm30, ymm22
	vpmadd52luq ymm9, ymm29, ymm8
	vpmadd52huq ymm7, ymm29, ymm8
	vpmadd52luq ymm9, ymm28, ymm24
	vpmadd52huq ymm7, ymm28, ymm24
	vpmadd52luq ymm9, ymm27, ymm25
	vpmadd52huq ymm7, ymm27, ymm25
	vpmadd52luq ymm9, ymm5, ymm5
	vpmadd52huq ymm7, ymm5, ymm5
	vpsllq ymm31, ymm7, 5
	vpaddq ymm31, ymm20, ymm31
	vpsllq ymm30, ymm19, 4
	vpaddq ymm30, ymm18, ymm30
	vpsllq ymm29, ymm17, 5
	vpaddq ymm29, ymm16, ymm29
	vpsllq ymm28, ymm15, 4
	vpaddq ymm28, ymm14, ymm28
	vpsllq ymm27, ymm13, 5
	vpaddq ymm4, ymm12, ymm27
	vpsllq ymm27, ymm11, 5
	vpaddq ymm5, ymm2, ymm27
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4736]
	vpsllq ymm27, ymm27, 4
	vpaddq ymm27, ymm0, ymm27
	vpsllq ymm25, ymm1, 5
	vpaddq ymm7, ymm6, ymm25
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4768]
	vpsllq ymm25, ymm25, 5
	vpaddq ymm8, ymm23, ymm25
	vpsllq ymm25, ymm3, 4
	vpaddq ymm26, ymm26, ymm25
	vpsllq ymm25, ymm21, 5
	vpaddq ymm10, ymm9, ymm25
	vmovdqa64 ymm0, ymm31
	vmovdqa64 ymm1, ymm30
	vmovdqa64 ymm2, ymm29
	vmovdqa64 ymm3, ymm28
	vmovdqa64 ymm6, ymm27
	vmovdqa64 ymm9, ymm26
	ret
.globl vg_p521_mul4_ifma
.p2align 5
vg_p521_mul4_ifma:
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm7, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10]
	vpaddq ymm23, ymm8, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+32]
	vpaddq ymm22, ymm9, ymm22
	vmovdqu64 ymm9, YMMWORD PTR [r10]
	vpaddq ymm9, ymm10, ymm9
	vmovdqu64 ymm10, YMMWORD PTR [r10+96]
	vpandq ymm10, ymm31, ymm10
	vmovdqu64 ymm8, YMMWORD PTR [r10+64]
	vpandq ymm8, ymm30, ymm8
	vmovdqu64 ymm7, YMMWORD PTR [r10+96]
	vpandq ymm7, ymm29, ymm7
	vmovdqu64 ymm6, YMMWORD PTR [r10+64]
	vpandq ymm6, ymm28, ymm6
	vmovdqu64 ymm5, YMMWORD PTR [r10+64]
	vpandq ymm5, ymm27, ymm5
	vmovdqu64 ymm4, YMMWORD PTR [r10+96]
	vpandq ymm4, ymm26, ymm4
	vmovdqu64 ymm3, YMMWORD PTR [r10+64]
	vpandq ymm3, ymm25, ymm3
	vmovdqu64 ymm2, YMMWORD PTR [r10+64]
	vpandq ymm2, ymm24, ymm2
	vmovdqu64 ymm1, YMMWORD PTR [r10+96]
	vpandq ymm1, ymm23, ymm1
	vmovdqu64 ymm0, YMMWORD PTR [r10+64]
	vpandq ymm0, ymm22, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm21
	vmovdqu64 ymm21, YMMWORD PTR [r10+64]
	vpandq ymm21, ymm9, ymm21
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 47
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 47
	vpsrlq ymm27, ymm27, 47
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 47
	vpsrlq ymm23, ymm23, 48
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm9, ymm9, 47
	vpaddq ymm10, ymm10, ymm9
	vpaddq ymm31, ymm8, ymm31
	vpaddq ymm30, ymm7, ymm30
	vpaddq ymm29, ymm6, ymm29
	vpaddq ymm28, ymm5, ymm28
	vpaddq ymm5, ymm4, ymm27
	vpaddq ymm6, ymm3, ymm26
	vpaddq ymm7, ymm2, ymm25
	vpaddq ymm8, ymm1, ymm24
	vpaddq ymm9, ymm0, ymm23
	vpaddq ymm27, ymm21, ymm22
	vmovdqu64 ymm26, YMMWORD PTR [r10]
	vpaddq ymm26, ymm11, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm12, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10]
	vpaddq ymm24, ymm13, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+32]
	vpaddq ymm23, ymm14, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10]
	vpaddq ymm22, ymm15, ymm22
	vmovdqu64 ymm21, YMMWORD PTR [r10]
	vpaddq ymm21, ymm16, ymm21
	vmovdqu64 ymm16, YMMWORD PTR [r10+32]
	vpaddq ymm16, ymm17, ymm16
	vmovdqu64 ymm17, YMMWORD PTR [r10]
	vpaddq ymm17, ymm18, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [r10]
	vpaddq ymm18, ymm19, ymm18
	vmovdqu64 ymm19, YMMWORD PTR [r10+32]
	vpaddq ymm19, ymm20, ymm19
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4736]
	vmovdqu64 ymm15, YMMWORD PTR [r10]
	vpaddq ymm15, ymm20, ymm15
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm26, ymm20
	vmovdqu64 ymm14, YMMWORD PTR [r10+64]
	vpandq ymm14, ymm25, ymm14
	vmovdqu64 ymm13, YMMWORD PTR [r10+96]
	vpandq ymm13, ymm24, ymm13
	vmovdqu64 ymm12, YMMWORD PTR [r10+64]
	vpandq ymm12, ymm23, ymm12
	vmovdqu64 ymm11, YMMWORD PTR [r10+64]
	vpandq ymm11, ymm22, ymm11
	vmovdqu64 ymm4, YMMWORD PTR [r10+96]
	vpandq ymm4, ymm21, ymm4
	vmovdqu64 ymm3, YMMWORD PTR [r10+64]
	vpandq ymm3, ymm16, ymm3
	vmovdqu64 ymm2, YMMWORD PTR [r10+64]
	vpandq ymm2, ymm17, ymm2
	vmovdqu64 ymm1, YMMWORD PTR [r10+96]
	vpandq ymm1, ymm18, ymm1
	vmovdqu64 ymm0, YMMWORD PTR [r10+64]
	vpandq ymm0, ymm19, ymm0
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm27
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vpandq ymm27, ymm15, ymm27
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 47
	vpsrlq ymm24, ymm24, 48
	vpsrlq ymm23, ymm23, 47
	vpsrlq ymm22, ymm22, 47
	vpsrlq ymm21, ymm21, 48
	vpsrlq ymm16, ymm16, 47
	vpsrlq ymm17, ymm17, 47
	vpsrlq ymm18, ymm18, 48
	vpsrlq ymm19, ymm19, 47
	vpsrlq ymm15, ymm15, 47
	vpaddq ymm20, ymm20, ymm15
	vpaddq ymm26, ymm14, ymm26
	vpaddq ymm13, ymm13, ymm25
	vpaddq ymm14, ymm12, ymm24
	vpaddq ymm15, ymm11, ymm23
	vpaddq ymm25, ymm4, ymm22
	vpaddq ymm24, ymm3, ymm21
	vpaddq ymm23, ymm2, ymm16
	vpaddq ymm22, ymm1, ymm17
	vpaddq ymm21, ymm0, ymm18
	vpaddq ymm27, ymm27, ymm19
	vmovdqu64 ymm19, YMMWORD PTR [rdi+4768]
	vmovdqa64 ymm0, ymm10
	vmovdqa64 ymm1, ymm31
	vmovdqa64 ymm2, ymm30
	vmovdqa64 ymm3, ymm29
	vmovdqa64 ymm4, ymm28
	vmovdqa64 ymm10, ymm19
	vmovdqa64 ymm11, ymm20
	vmovdqa64 ymm12, ymm26
	vmovdqa64 ymm16, ymm25
	vmovdqa64 ymm17, ymm24
	vmovdqa64 ymm18, ymm23
	vmovdqa64 ymm19, ymm22
	vmovdqa64 ymm20, ymm21
	vmovdqa64 ymm21, ymm27
	vpaddq ymm31, ymm11, ymm11
	vpaddq ymm31, ymm12, ymm12
	vpaddq ymm30, ymm13, ymm13
	vpaddq ymm29, ymm14, ymm14
	vpaddq ymm28, ymm15, ymm15
	vpaddq ymm27, ymm16, ymm16
	vpaddq ymm26, ymm17, ymm17
	vpaddq ymm25, ymm18, ymm18
	vpaddq ymm24, ymm19, ymm19
	vpaddq ymm23, ymm20, ymm20
	vpaddq ymm22, ymm21, ymm21
	vmovdqu64 YMMWORD PTR [rdi+4736], ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4768], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm11
	vpmadd52luq ymm17, ymm1, ymm22
	vpmadd52huq ymm20, ymm1, ymm22
	vpmadd52luq ymm17, ymm2, ymm23
	vpmadd52huq ymm20, ymm2, ymm23
	vpmadd52luq ymm17, ymm3, ymm24
	vpmadd52huq ymm20, ymm3, ymm24
	vpmadd52luq ymm17, ymm4, ymm25
	vpmadd52huq ymm20, ymm4, ymm25
	vpmadd52luq ymm17, ymm5, ymm26
	vpmadd52huq ymm20, ymm5, ymm26
	vpmadd52luq ymm17, ymm6, ymm27
	vpmadd52huq ymm20, ymm6, ymm27
	vpmadd52luq ymm17, ymm7, ymm28
	vpmadd52huq ymm20, ymm7, ymm28
	vpmadd52luq ymm17, ymm8, ymm29
	vpmadd52huq ymm20, ymm8, ymm29
	vpmadd52luq ymm17, ymm9, ymm30
	vpmadd52huq ymm20, ymm9, ymm30
	vpmadd52luq ymm17, ymm10, ymm31
	vpmadd52huq ymm20, ymm10, ymm31
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4800], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm12
	vpmadd52luq ymm24, ymm1, ymm11
	vpmadd52huq ymm20, ymm1, ymm11
	vpmadd52luq ymm24, ymm2, ymm21
	vpmadd52huq ymm20, ymm2, ymm21
	vpmadd52luq ymm24, ymm3, ymm23
	vpmadd52huq ymm20, ymm3, ymm23
	vpmadd52luq ymm24, ymm4, ymm19
	vpmadd52huq ymm20, ymm4, ymm19
	vpmadd52luq ymm24, ymm5, ymm18
	vpmadd52huq ymm20, ymm5, ymm18
	vpmadd52luq ymm24, ymm6, ymm26
	vpmadd52huq ymm20, ymm6, ymm26
	vpmadd52luq ymm24, ymm7, ymm16
	vpmadd52huq ymm20, ymm7, ymm16
	vpmadd52luq ymm24, ymm8, ymm15
	vpmadd52huq ymm20, ymm8, ymm15
	vpmadd52luq ymm24, ymm9, ymm29
	vpmadd52huq ymm20, ymm9, ymm29
	vpmadd52luq ymm24, ymm10, ymm13
	vpmadd52huq ymm20, ymm10, ymm13
	vmovdqu64 YMMWORD PTR [rdi+4832], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm13
	vmovdqu64 YMMWORD PTR [rdi+4864], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm13
	vpmadd52luq ymm20, ymm1, ymm31
	vpmadd52huq ymm24, ymm1, ymm31
	vpmadd52luq ymm20, ymm2, ymm11
	vpmadd52huq ymm24, ymm2, ymm11
	vpmadd52luq ymm20, ymm3, ymm22
	vpmadd52huq ymm24, ymm3, ymm22
	vpmadd52luq ymm20, ymm4, ymm23
	vpmadd52huq ymm24, ymm4, ymm23
	vpmadd52luq ymm20, ymm5, ymm19
	vpmadd52huq ymm24, ymm5, ymm19
	vpmadd52luq ymm20, ymm6, ymm25
	vpmadd52huq ymm24, ymm6, ymm25
	vpmadd52luq ymm20, ymm7, ymm26
	vpmadd52huq ymm24, ymm7, ymm26
	vpmadd52luq ymm20, ymm8, ymm16
	vpmadd52huq ymm24, ymm8, ymm16
	vpmadd52luq ymm20, ymm9, ymm28
	vpmadd52huq ymm24, ymm9, ymm28
	vpmadd52luq ymm20, ymm10, ymm29
	vpmadd52huq ymm24, ymm10, ymm29
	vmovdqu64 YMMWORD PTR [rdi+4896], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm14
	vmovdqu64 YMMWORD PTR [rdi+4928], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm14
	vpmadd52luq ymm24, ymm1, ymm13
	vpmadd52huq ymm20, ymm1, ymm13
	vpmadd52luq ymm24, ymm2, ymm12
	vpmadd52huq ymm20, ymm2, ymm12
	vpmadd52luq ymm24, ymm3, ymm11
	vpmadd52huq ymm20, ymm3, ymm11
	vpmadd52luq ymm24, ymm4, ymm21
	vpmadd52huq ymm20, ymm4, ymm21
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4768]
	vpmadd52luq ymm24, ymm5, ymm14
	vpmadd52huq ymm20, ymm5, ymm14
	vpmadd52luq ymm24, ymm6, ymm19
	vpmadd52huq ymm20, ymm6, ymm19
	vpmadd52luq ymm24, ymm7, ymm18
	vpmadd52huq ymm20, ymm7, ymm18
	vmovdqu64 YMMWORD PTR [rdi+4960], ymm17
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4736]
	vpmadd52luq ymm24, ymm8, ymm17
	vpmadd52huq ymm20, ymm8, ymm17
	vpmadd52luq ymm24, ymm9, ymm16
	vpmadd52huq ymm20, ymm9, ymm16
	vpmadd52luq ymm24, ymm10, ymm15
	vpmadd52huq ymm20, ymm10, ymm15
	vmovdqu64 YMMWORD PTR [rdi+4992], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm15
	vmovdqu64 YMMWORD PTR [rdi+5024], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm15
	vpmadd52luq ymm20, ymm1, ymm29
	vpmadd52huq ymm24, ymm1, ymm29
	vpmadd52luq ymm20, ymm2, ymm13
	vpmadd52huq ymm24, ymm2, ymm13
	vpmadd52luq ymm20, ymm3, ymm31
	vpmadd52huq ymm24, ymm3, ymm31
	vpmadd52luq ymm20, ymm4, ymm11
	vpmadd52huq ymm24, ymm4, ymm11
	vpmadd52luq ymm20, ymm5, ymm21
	vpmadd52huq ymm24, ymm5, ymm21
	vpmadd52luq ymm20, ymm6, ymm23
	vpmadd52huq ymm24, ymm6, ymm23
	vpmadd52luq ymm20, ymm7, ymm19
	vpmadd52huq ymm24, ymm7, ymm19
	vpmadd52luq ymm20, ymm8, ymm18
	vpmadd52huq ymm24, ymm8, ymm18
	vpmadd52luq ymm20, ymm9, ymm26
	vpmadd52huq ymm24, ymm9, ymm26
	vpmadd52luq ymm20, ymm10, ymm16
	vpmadd52huq ymm24, ymm10, ymm16
	vmovdqu64 YMMWORD PTR [rdi+5056], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+5088], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm0, ymm16
	vpmadd52luq ymm24, ymm1, ymm28
	vpmadd52huq ymm20, ymm1, ymm28
	vpmadd52luq ymm24, ymm2, ymm29
	vpmadd52huq ymm20, ymm2, ymm29
	vpmadd52luq ymm24, ymm3, ymm30
	vpmadd52huq ymm20, ymm3, ymm30
	vpmadd52luq ymm24, ymm4, ymm31
	vpmadd52huq ymm20, ymm4, ymm31
	vpmadd52luq ymm24, ymm5, ymm11
	vpmadd52huq ymm20, ymm5, ymm11
	vpmadd52luq ymm24, ymm6, ymm22
	vpmadd52huq ymm20, ymm6, ymm22
	vpmadd52luq ymm24, ymm7, ymm23
	vpmadd52huq ymm20, ymm7, ymm23
	vpmadd52luq ymm24, ymm8, ymm19
	vpmadd52huq ymm20, ymm8, ymm19
	vpmadd52luq ymm24, ymm9, ymm25
	vpmadd52huq ymm20, ymm9, ymm25
	vpmadd52luq ymm24, ymm10, ymm26
	vpmadd52huq ymm20, ymm10, ymm26
	vmovdqu64 YMMWORD PTR [rdi+5120], ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52luq ymm20, ymm0, ymm17
	vmovdqu64 YMMWORD PTR [rdi+5152], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm17
	vpmadd52luq ymm20, ymm1, ymm16
	vpmadd52huq ymm24, ymm1, ymm16
	vpmadd52luq ymm20, ymm2, ymm15
	vpmadd52huq ymm24, ymm2, ymm15
	vpmadd52luq ymm20, ymm3, ymm29
	vpmadd52huq ymm24, ymm3, ymm29
	vpmadd52luq ymm20, ymm4, ymm13
	vpmadd52huq ymm24, ymm4, ymm13
	vpmadd52luq ymm20, ymm5, ymm12
	vpmadd52huq ymm24, ymm5, ymm12
	vpmadd52luq ymm20, ymm6, ymm11
	vpmadd52huq ymm24, ymm6, ymm11
	vpmadd52luq ymm20, ymm7, ymm21
	vpmadd52huq ymm24, ymm7, ymm21
	vpmadd52luq ymm20, ymm8, ymm14
	vpmadd52huq ymm24, ymm8, ymm14
	vpmadd52luq ymm20, ymm9, ymm19
	vpmadd52huq ymm24, ymm9, ymm19
	vpmadd52luq ymm20, ymm10, ymm18
	vpmadd52huq ymm24, ymm10, ymm18
	vpxorq ymm17, ymm17, ymm17
	vpmadd52luq ymm17, ymm0, ymm18
	vmovdqu64 YMMWORD PTR [rdi+5184], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52huq ymm24, ymm0, ymm18
	vpmadd52luq ymm17, ymm1, ymm26
	vpmadd52huq ymm24, ymm1, ymm26
	vpmadd52luq ymm17, ymm2, ymm16
	vpmadd52huq ymm24, ymm2, ymm16
	vpmadd52luq ymm17, ymm3, ymm28
	vpmadd52huq ymm24, ymm3, ymm28
	vpmadd52luq ymm17, ymm4, ymm29
	vpmadd52huq ymm24, ymm4, ymm29
	vpmadd52luq ymm17, ymm5, ymm13
	vpmadd52huq ymm24, ymm5, ymm13
	vpmadd52luq ymm17, ymm6, ymm31
	vpmadd52huq ymm24, ymm6, ymm31
	vpmadd52luq ymm17, ymm7, ymm11
	vpmadd52huq ymm24, ymm7, ymm11
	vpmadd52luq ymm17, ymm8, ymm21
	vpmadd52huq ymm24, ymm8, ymm21
	vpmadd52luq ymm17, ymm9, ymm23
	vpmadd52huq ymm24, ymm9, ymm23
	vpmadd52luq ymm17, ymm10, ymm19
	vpmadd52huq ymm24, ymm10, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5216], ymm24
	vpxorq ymm24, ymm24, ymm24
	vpmadd52luq ymm24, ymm0, ymm19
	vmovdqu64 YMMWORD PTR [rdi+5248], ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm0, ymm19
	vpmadd52luq ymm24, ymm1, ymm25
	vpmadd52huq ymm17, ymm1, ymm25
	vpmadd52luq ymm24, ymm2, ymm26
	vpmadd52huq ymm17, ymm2, ymm26
	vpmadd52luq ymm24, ymm3, ymm27
	vpmadd52huq ymm17, ymm3, ymm27
	vpmadd52luq ymm24, ymm4, ymm28
	vpmadd52huq ymm17, ymm4, ymm28
	vpmadd52luq ymm24, ymm5, ymm29
	vpmadd52huq ymm17, ymm5, ymm29
	vpmadd52luq ymm24, ymm6, ymm30
	vpmadd52huq ymm17, ymm6, ymm30
	vpmadd52luq ymm24, ymm7, ymm31
	vpmadd52huq ymm17, ymm7, ymm31
	vpmadd52luq ymm24, ymm8, ymm11
	vpmadd52huq ymm17, ymm8, ymm11
	vpmadd52luq ymm24, ymm9, ymm22
	vpmadd52huq ymm17, ymm9, ymm22
	vpmadd52luq ymm24, ymm10, ymm23
	vpmadd52huq ymm17, ymm10, ymm23
	vpxorq ymm30, ymm30, ymm30
	vpmadd52luq ymm30, ymm0, ymm14
	vpxorq ymm27, ymm27, ymm27
	vpmadd52huq ymm27, ymm0, ymm14
	vpmadd52luq ymm30, ymm1, ymm19
	vpmadd52huq ymm27, ymm1, ymm19
	vpmadd52luq ymm30, ymm2, ymm18
	vpmadd52huq ymm27, ymm2, ymm18
	vpmadd52luq ymm30, ymm3, ymm26
	vpmadd52huq ymm27, ymm3, ymm26
	vpmadd52luq ymm30, ymm4, ymm16
	vpmadd52huq ymm27, ymm4, ymm16
	vpmadd52luq ymm30, ymm5, ymm15
	vpmadd52huq ymm27, ymm5, ymm15
	vpmadd52luq ymm30, ymm6, ymm29
	vpmadd52huq ymm27, ymm6, ymm29
	vpmadd52luq ymm30, ymm7, ymm13
	vpmadd52huq ymm27, ymm7, ymm13
	vpmadd52luq ymm30, ymm8, ymm12
	vpmadd52huq ymm27, ymm8, ymm12
	vpmadd52luq ymm30, ymm9, ymm11
	vpmadd52huq ymm27, ymm9, ymm11
	vpmadd52luq ymm30, ymm10, ymm21
	vpmadd52huq ymm27, ymm10, ymm21
	vpxorq ymm22, ymm22, ymm22
	vpmadd52luq ymm22, ymm0, ymm21
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm0, ymm21
	vpmadd52luq ymm22, ymm1, ymm23
	vpmadd52huq ymm18, ymm1, ymm23
	vpmadd52luq ymm22, ymm2, ymm19
	vpmadd52huq ymm18, ymm2, ymm19
	vpmadd52luq ymm22, ymm3, ymm25
	vpmadd52huq ymm18, ymm3, ymm25
	vpmadd52luq ymm22, ymm4, ymm26
	vpmadd52huq ymm18, ymm4, ymm26
	vpmadd52luq ymm22, ymm5, ymm16
	vpmadd52huq ymm18, ymm5, ymm16
	vpmadd52luq ymm22, ymm6, ymm28
	vpmadd52huq ymm18, ymm6, ymm28
	vpmadd52luq ymm22, ymm7, ymm29
	vpmadd52huq ymm18, ymm7, ymm29
	vpmadd52luq ymm22, ymm8, ymm13
	vpmadd52huq ymm18, ymm8, ymm13
	vpmadd52luq ymm22, ymm9, ymm31
	vpmadd52huq ymm18, ymm9, ymm31
	vpmadd52luq ymm22, ymm10, ymm11
	vpmadd52huq ymm18, ymm10, ymm11
	vpsllq ymm31, ymm18, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+4960]
	vpaddq ymm0, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4800]
	vpsllq ymm31, ymm31, 4
	vmovdqu64 ymm29, YMMWORD PTR [rdi+4864]
	vpaddq ymm1, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4832]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+4928]
	vpaddq ymm2, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4896]
	vpsllq ymm31, ymm31, 4
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5024]
	vpaddq ymm3, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+4992]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5088]
	vpaddq ymm4, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5056]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5152]
	vpaddq ymm5, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5120]
	vpsllq ymm31, ymm31, 4
	vpaddq ymm6, ymm20, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5184]
	vpsllq ymm31, ymm31, 5
	vmovdqu64 ymm29, YMMWORD PTR [rdi+5248]
	vpaddq ymm7, ymm29, ymm31
	vmovdqu64 ymm31, YMMWORD PTR [rdi+5216]
	vpsllq ymm31, ymm31, 5
	vpaddq ymm8, ymm24, ymm31
	vpsllq ymm31, ymm17, 4
	vpaddq ymm9, ymm30, ymm31
	vpsllq ymm31, ymm27, 5
	vpaddq ymm10, ymm22, ymm31
	ret
.globl o384
.p2align 5
o384:
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2496]
	vpsubq ymm0, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2528]
	vpsubq ymm1, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
	vpsubq ymm2, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2592]
	vpsubq ymm3, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2624]
	vpsubq ymm4, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2656]
	vpsubq ymm5, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2688]
	vpsubq ymm6, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm16, 221
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2720]
	vpsubq ymm7, ymm17, ymm16
	vpermq ymm18, ymm18, 255
	vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm18, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	call vg_p384_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm0, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm0, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm8, ymm17
	vpternlogq ymm8, ymm18, ymm29, 216
	vmovdqa64 ymm0, ymm17
	vpternlogq ymm0, ymm19, ymm29, 216
	vpternlogq ymm0, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm1, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm1, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm9, ymm17
	vpternlogq ymm9, ymm18, ymm29, 216
	vmovdqa64 ymm1, ymm17
	vpternlogq ymm1, ymm19, ymm29, 216
	vpternlogq ymm1, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm2, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm2, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm10, ymm17
	vpternlogq ymm10, ymm18, ymm29, 216
	vmovdqa64 ymm2, ymm17
	vpternlogq ymm2, ymm19, ymm29, 216
	vpternlogq ymm2, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm3, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm3, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm11, ymm17
	vpternlogq ymm11, ymm18, ymm29, 216
	vmovdqa64 ymm3, ymm17
	vpternlogq ymm3, ymm19, ymm29, 216
	vpternlogq ymm3, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm4, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm4, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm12, ymm17
	vpternlogq ymm12, ymm18, ymm29, 216
	vmovdqa64 ymm4, ymm17
	vpternlogq ymm4, ymm19, ymm29, 216
	vpternlogq ymm4, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm5, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm5, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm13, ymm17
	vpternlogq ymm13, ymm18, ymm29, 216
	vmovdqa64 ymm5, ymm17
	vpternlogq ymm5, ymm19, ymm29, 216
	vpternlogq ymm5, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm6, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm6, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm14, ymm17
	vpternlogq ymm14, ymm18, ymm29, 216
	vmovdqa64 ymm6, ymm17
	vpternlogq ymm6, ymm19, ymm29, 216
	vpternlogq ymm6, ymm20, ymm30, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 170
	vpermq ymm17, ymm7, 0
	vpaddq ymm16, ymm16, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm16
	vpaddq ymm17, ymm16, ymm16
	vpermq ymm19, ymm7, 85
	vpermq ymm20, ymm18, 85
	vmovdqa64 ymm15, ymm17
	vpternlogq ymm15, ymm18, ymm29, 216
	vmovdqa64 ymm7, ymm17
	vpternlogq ymm7, ymm19, ymm29, 216
	vpternlogq ymm7, ymm20, ymm30, 216
	call vg_p384_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpaddq ymm16, ymm0, ymm0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm0, 170
	vpermq ymm8, ymm0, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2496]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3008]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm18
	vpternlogq ymm0, ymm16, ymm29, 216
	vpternlogq ymm0, ymm20, ymm30, 216
	vpternlogq ymm0, ymm18, ymm31, 216
	vpternlogq ymm8, ymm16, ymm29, 216
	vpternlogq ymm8, ymm18, ymm31, 216
	vpaddq ymm16, ymm1, ymm1
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm1, 170
	vpermq ymm9, ymm1, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2528]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3040]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm18
	vpternlogq ymm1, ymm16, ymm29, 216
	vpternlogq ymm1, ymm20, ymm30, 216
	vpternlogq ymm1, ymm18, ymm31, 216
	vpternlogq ymm9, ymm16, ymm29, 216
	vpternlogq ymm9, ymm18, ymm31, 216
	vpaddq ymm16, ymm2, ymm2
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm2, 170
	vpermq ymm10, ymm2, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2560]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3072]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm18
	vpternlogq ymm2, ymm16, ymm29, 216
	vpternlogq ymm2, ymm20, ymm30, 216
	vpternlogq ymm2, ymm18, ymm31, 216
	vpternlogq ymm10, ymm16, ymm29, 216
	vpternlogq ymm10, ymm18, ymm31, 216
	vpaddq ymm16, ymm3, ymm3
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm3, 170
	vpermq ymm11, ymm3, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2592]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3104]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm18
	vpternlogq ymm3, ymm16, ymm29, 216
	vpternlogq ymm3, ymm20, ymm30, 216
	vpternlogq ymm3, ymm18, ymm31, 216
	vpternlogq ymm11, ymm16, ymm29, 216
	vpternlogq ymm11, ymm18, ymm31, 216
	vpaddq ymm16, ymm4, ymm4
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm4, 170
	vpermq ymm12, ymm4, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3136]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm18
	vpternlogq ymm4, ymm16, ymm29, 216
	vpternlogq ymm4, ymm20, ymm30, 216
	vpternlogq ymm4, ymm18, ymm31, 216
	vpternlogq ymm12, ymm16, ymm29, 216
	vpternlogq ymm12, ymm18, ymm31, 216
	vpaddq ymm16, ymm5, ymm5
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm5, 170
	vpermq ymm13, ymm5, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2656]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3168]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm18
	vpternlogq ymm5, ymm16, ymm29, 216
	vpternlogq ymm5, ymm20, ymm30, 216
	vpternlogq ymm5, ymm18, ymm31, 216
	vpternlogq ymm13, ymm16, ymm29, 216
	vpternlogq ymm13, ymm18, ymm31, 216
	vpaddq ymm16, ymm6, ymm6
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm6, 170
	vpermq ymm14, ymm6, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2688]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3200]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm18
	vpternlogq ymm6, ymm16, ymm29, 216
	vpternlogq ymm6, ymm20, ymm30, 216
	vpternlogq ymm6, ymm18, ymm31, 216
	vpternlogq ymm14, ymm16, ymm29, 216
	vpternlogq ymm14, ymm18, ymm31, 216
	vpaddq ymm16, ymm7, ymm7
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm17, 85
	vpsubq ymm16, ymm16, ymm17
	vpermq ymm18, ymm7, 170
	vpermq ymm15, ymm7, 85
	vpternlogq ymm18, ymm16, ymm29, 216
	vmovdqu64 ymm20, YMMWORD PTR [rdi+2720]
	vpxorq ymm21, ymm21, ymm21
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3232]
	vpsubq ymm20, ymm21, ymm20
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm18
	vpternlogq ymm7, ymm16, ymm29, 216
	vpternlogq ymm7, ymm20, ymm30, 216
	vpternlogq ymm7, ymm18, ymm31, 216
	vpternlogq ymm15, ymm16, ymm29, 216
	vpternlogq ymm15, ymm18, ymm31, 216
	call vg_p384_mul4_ifma
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 85
	vpsubq ymm17, ymm0, ymm16
	vpermq ymm18, ymm0, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm0, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm0, ymm17, ymm20
	vpaddq ymm8, ymm17, ymm20
	vpternlogq ymm8, ymm16, ymm28, 216
	vpternlogq ymm8, ymm19, ymm29, 216
	vpternlogq ymm8, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3008]
	vpternlogq ymm0, ymm20, ymm29, 216
	vpternlogq ymm0, ymm18, ymm28, 216
	vpternlogq ymm0, ymm17, ymm31, 216
	vpermq ymm16, ymm1, 85
	vpsubq ymm17, ymm1, ymm16
	vpermq ymm18, ymm1, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm1, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm1, ymm17, ymm20
	vpaddq ymm9, ymm17, ymm20
	vpternlogq ymm9, ymm16, ymm28, 216
	vpternlogq ymm9, ymm19, ymm29, 216
	vpternlogq ymm9, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3040]
	vpternlogq ymm1, ymm20, ymm29, 216
	vpternlogq ymm1, ymm18, ymm28, 216
	vpternlogq ymm1, ymm17, ymm31, 216
	vpermq ymm16, ymm2, 85
	vpsubq ymm17, ymm2, ymm16
	vpermq ymm18, ymm2, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm2, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm2, ymm17, ymm20
	vpaddq ymm10, ymm17, ymm20
	vpternlogq ymm10, ymm16, ymm28, 216
	vpternlogq ymm10, ymm19, ymm29, 216
	vpternlogq ymm10, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3072]
	vpternlogq ymm2, ymm20, ymm29, 216
	vpternlogq ymm2, ymm18, ymm28, 216
	vpternlogq ymm2, ymm17, ymm31, 216
	vpermq ymm16, ymm3, 85
	vpsubq ymm17, ymm3, ymm16
	vpermq ymm18, ymm3, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm3, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm3, ymm17, ymm20
	vpaddq ymm11, ymm17, ymm20
	vpternlogq ymm11, ymm16, ymm28, 216
	vpternlogq ymm11, ymm19, ymm29, 216
	vpternlogq ymm11, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3104]
	vpternlogq ymm3, ymm20, ymm29, 216
	vpternlogq ymm3, ymm18, ymm28, 216
	vpternlogq ymm3, ymm17, ymm31, 216
	vpermq ymm16, ymm4, 85
	vpsubq ymm17, ymm4, ymm16
	vpermq ymm18, ymm4, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm4, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm4, ymm17, ymm20
	vpaddq ymm12, ymm17, ymm20
	vpternlogq ymm12, ymm16, ymm28, 216
	vpternlogq ymm12, ymm19, ymm29, 216
	vpternlogq ymm12, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3136]
	vpternlogq ymm4, ymm20, ymm29, 216
	vpternlogq ymm4, ymm18, ymm28, 216
	vpternlogq ymm4, ymm17, ymm31, 216
	vpermq ymm16, ymm5, 85
	vpsubq ymm17, ymm5, ymm16
	vpermq ymm18, ymm5, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm5, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm5, ymm17, ymm20
	vpaddq ymm13, ymm17, ymm20
	vpternlogq ymm13, ymm16, ymm28, 216
	vpternlogq ymm13, ymm19, ymm29, 216
	vpternlogq ymm13, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3168]
	vpternlogq ymm5, ymm20, ymm29, 216
	vpternlogq ymm5, ymm18, ymm28, 216
	vpternlogq ymm5, ymm17, ymm31, 216
	vpermq ymm16, ymm6, 85
	vpsubq ymm17, ymm6, ymm16
	vpermq ymm18, ymm6, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm6, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm6, ymm17, ymm20
	vpaddq ymm14, ymm17, ymm20
	vpternlogq ymm14, ymm16, ymm28, 216
	vpternlogq ymm14, ymm19, ymm29, 216
	vpternlogq ymm14, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3200]
	vpternlogq ymm6, ymm20, ymm29, 216
	vpternlogq ymm6, ymm18, ymm28, 216
	vpternlogq ymm6, ymm17, ymm31, 216
	vpermq ymm16, ymm7, 85
	vpsubq ymm17, ymm7, ymm16
	vpermq ymm18, ymm7, 170
	vpaddq ymm19, ymm18, ymm18
	vpsubq ymm17, ymm17, ymm19
	vpermq ymm17, ymm17, 0
	vpermq ymm20, ymm7, 255
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm19, ymm19, ymm17
	vpternlogq ymm19, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm19
	vpsubq ymm19, ymm18, ymm17
	vpsubq ymm7, ymm17, ymm20
	vpaddq ymm15, ymm17, ymm20
	vpternlogq ymm15, ymm16, ymm28, 216
	vpternlogq ymm15, ymm19, ymm29, 216
	vpternlogq ymm15, ymm17, ymm31, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3232]
	vpternlogq ymm7, ymm20, ymm29, 216
	vpternlogq ymm7, ymm18, ymm28, 216
	vpternlogq ymm7, ymm17, ymm31, 216
	call vg_p384_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm16, ymm0, 255
	vpermq ymm17, ymm0, 85
	vpsubq ymm17, ymm0, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm0, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm0, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm17
	vpermq ymm16, ymm1, 255
	vpermq ymm17, ymm1, 85
	vpsubq ymm17, ymm1, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm1, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm1, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm17
	vpermq ymm16, ymm2, 255
	vpermq ymm17, ymm2, 85
	vpsubq ymm17, ymm2, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm2, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm2, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm17
	vpermq ymm16, ymm3, 255
	vpermq ymm17, ymm3, 85
	vpsubq ymm17, ymm3, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm3, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm3, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm17
	vpermq ymm16, ymm4, 255
	vpermq ymm17, ymm4, 85
	vpsubq ymm17, ymm4, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm4, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm4, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm17
	vpermq ymm16, ymm5, 255
	vpermq ymm17, ymm5, 85
	vpsubq ymm17, ymm5, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm5, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm5, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm17
	vpermq ymm16, ymm6, 255
	vpermq ymm17, ymm6, 85
	vpsubq ymm17, ymm6, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm6, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm6, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm17
	vpermq ymm16, ymm7, 255
	vpermq ymm17, ymm7, 85
	vpsubq ymm17, ymm7, ymm17
	vpermq ymm17, ymm17, 0
	vpaddq ymm17, ymm17, ymm17
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
	vpandq ymm18, ymm18, ymm31
	vpaddq ymm17, ymm17, ymm18
	vpermq ymm19, ymm7, 170
	vpaddq ymm20, ymm19, ymm19
	vpaddq ymm19, ymm19, ymm20
	vpaddq ymm19, ymm19, ymm19
	vpternlogq ymm17, ymm19, ymm29, 216
	vmovdqa64 ymm7, ymm17
	vpternlogq ymm17, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm17
	ret
.globl n384
.p2align 5
n384:
vpbroadcastq ymm0, QWORD PTR [rdi+2512]
vmovdqu64 ymm8, [rdi+2240]
vpbroadcastq ymm1, QWORD PTR [rdi+2544]
vmovdqu64 ymm9, [rdi+2272]
vpbroadcastq ymm2, QWORD PTR [rdi+2576]
vmovdqu64 ymm10, [rdi+2304]
vpbroadcastq ymm3, QWORD PTR [rdi+2608]
vmovdqu64 ymm11, [rdi+2336]
vpbroadcastq ymm4, QWORD PTR [rdi+2640]
vmovdqu64 ymm12, [rdi+2368]
vpbroadcastq ymm5, QWORD PTR [rdi+2672]
vmovdqu64 ymm13, [rdi+2400]
vpbroadcastq ymm6, QWORD PTR [rdi+2704]
vmovdqu64 ymm14, [rdi+2432]
vpbroadcastq ymm7, QWORD PTR [rdi+2736]
vmovdqu64 ymm15, [rdi+2464]
call vg_p384_mul4_ifma
vmovdqu64 ymm30, YMMWORD PTR msk2[rip]
vmovdqu64 ymm29, YMMWORD PTR msk6[rip]
vpermq ymm16, ymm0, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2520]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2496]
vmovdqu64 [rdi+3008], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm8, ymm16
vpternlogq ymm16, ymm0, ymm30, 0xD8
vpternlogq ymm8, ymm18, ymm29, 0xD8
vmovdqa64 ymm0, ymm16
vpermq ymm16, ymm1, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2552]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2528]
vmovdqu64 [rdi+3040], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm9, ymm16
vpternlogq ymm16, ymm1, ymm30, 0xD8
vpternlogq ymm9, ymm18, ymm29, 0xD8
vmovdqa64 ymm1, ymm16
vpermq ymm16, ymm2, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2584]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2560]
vmovdqu64 [rdi+3072], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm10, ymm16
vpternlogq ymm16, ymm2, ymm30, 0xD8
vpternlogq ymm10, ymm18, ymm29, 0xD8
vmovdqa64 ymm2, ymm16
vpermq ymm16, ymm3, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2616]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2592]
vmovdqu64 [rdi+3104], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm11, ymm16
vpternlogq ymm16, ymm3, ymm30, 0xD8
vpternlogq ymm11, ymm18, ymm29, 0xD8
vmovdqa64 ymm3, ymm16
vpermq ymm16, ymm4, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2648]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2624]
vmovdqu64 [rdi+3136], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm12, ymm16
vpternlogq ymm16, ymm4, ymm30, 0xD8
vpternlogq ymm12, ymm18, ymm29, 0xD8
vmovdqa64 ymm4, ymm16
vpermq ymm16, ymm5, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2680]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2656]
vmovdqu64 [rdi+3168], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm13, ymm16
vpternlogq ymm16, ymm5, ymm30, 0xD8
vpternlogq ymm13, ymm18, ymm29, 0xD8
vmovdqa64 ymm5, ymm16
vpermq ymm16, ymm6, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2712]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2688]
vmovdqu64 [rdi+3200], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm14, ymm16
vpternlogq ymm16, ymm6, ymm30, 0xD8
vpternlogq ymm14, ymm18, ymm29, 0xD8
vmovdqa64 ymm6, ymm16
vpermq ymm16, ymm7, 0
vpbroadcastq ymm17, QWORD PTR [rdi+2744]
vpaddq ymm16, ymm16, ymm17
vpbroadcastq ymm18, QWORD PTR [rdi+2720]
vmovdqu64 [rdi+3232], ymm16
vpaddq ymm16, ymm16, ymm16
vmovdqa64 ymm15, ymm16
vpternlogq ymm16, ymm7, ymm30, 0xD8
vpternlogq ymm15, ymm18, ymm29, 0xD8
vmovdqa64 ymm7, ymm16
call vg_p384_mul4_ifma
vmovdqu64 ymm30, YMMWORD PTR msk2[rip]
vmovdqu64 ymm31, YMMWORD PTR msk1[rip]
vmovdqu64 ymm28, YMMWORD PTR msk8[rip]
vpaddq ymm16, ymm0, ymm0
vpbroadcastq ymm17, QWORD PTR [rdi+2760]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm0, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3008]
vmovdqa64 ymm8, ymm0
vmovdqu64 ymm19, [rdi+2496]
vmovdqu64 [rdi+3008], ymm0
vpternlogq ymm0, ymm18, ymm31, 0xD8
vpternlogq ymm0, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm1, ymm1
vpbroadcastq ymm17, QWORD PTR [rdi+2792]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm1, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3040]
vmovdqa64 ymm9, ymm1
vmovdqu64 ymm19, [rdi+2528]
vmovdqu64 [rdi+3040], ymm1
vpternlogq ymm1, ymm18, ymm31, 0xD8
vpternlogq ymm1, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm2, ymm2
vpbroadcastq ymm17, QWORD PTR [rdi+2824]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm2, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3072]
vmovdqa64 ymm10, ymm2
vmovdqu64 ymm19, [rdi+2560]
vmovdqu64 [rdi+3072], ymm2
vpternlogq ymm2, ymm18, ymm31, 0xD8
vpternlogq ymm2, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm3, ymm3
vpbroadcastq ymm17, QWORD PTR [rdi+2856]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm3, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3104]
vmovdqa64 ymm11, ymm3
vmovdqu64 ymm19, [rdi+2592]
vmovdqu64 [rdi+3104], ymm3
vpternlogq ymm3, ymm18, ymm31, 0xD8
vpternlogq ymm3, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm4, ymm4
vpbroadcastq ymm17, QWORD PTR [rdi+2888]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm4, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3136]
vmovdqa64 ymm12, ymm4
vmovdqu64 ymm19, [rdi+2624]
vmovdqu64 [rdi+3136], ymm4
vpternlogq ymm4, ymm18, ymm31, 0xD8
vpternlogq ymm4, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm5, ymm5
vpbroadcastq ymm17, QWORD PTR [rdi+2920]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm5, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3168]
vmovdqa64 ymm13, ymm5
vmovdqu64 ymm19, [rdi+2656]
vmovdqu64 [rdi+3168], ymm5
vpternlogq ymm5, ymm18, ymm31, 0xD8
vpternlogq ymm5, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm6, ymm6
vpbroadcastq ymm17, QWORD PTR [rdi+2952]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm6, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3200]
vmovdqa64 ymm14, ymm6
vmovdqu64 ymm19, [rdi+2688]
vmovdqu64 [rdi+3200], ymm6
vpternlogq ymm6, ymm18, ymm31, 0xD8
vpternlogq ymm6, ymm19, ymm28, 0xD8
vpaddq ymm16, ymm7, ymm7
vpbroadcastq ymm17, QWORD PTR [rdi+2984]
vpsubq ymm16, ymm16, ymm17
vpternlogq ymm7, ymm16, ymm30, 0xD8
vmovdqu64 ymm18, [rdi+3232]
vmovdqa64 ymm15, ymm7
vmovdqu64 ymm19, [rdi+2720]
vmovdqu64 [rdi+3232], ymm7
vpternlogq ymm7, ymm18, ymm31, 0xD8
vpternlogq ymm7, ymm19, ymm28, 0xD8
call vg_p384_mul4_ifma
vmovdqu64 ymm30, YMMWORD PTR msk2[rip]
vmovdqu64 ymm31, YMMWORD PTR msk1[rip]
vmovdqu64 ymm28, YMMWORD PTR msk8[rip]
vmovdqu64 ymm27, YMMWORD PTR msk4[rip]
vpshufd ymm16, ymm0, 78
vpermq ymm17, ymm0, 255
vpsubq ymm16, ymm0, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3008]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm8, ymm0
vpternlogq ymm8, ymm19, ymm30, 0xD8
vpternlogq ymm8, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2760]
vpternlogq ymm16, ymm0, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2496], ymm16
vmovdqa64 ymm0, ymm16
vpshufd ymm16, ymm1, 78
vpermq ymm17, ymm1, 255
vpsubq ymm16, ymm1, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3040]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm9, ymm1
vpternlogq ymm9, ymm19, ymm30, 0xD8
vpternlogq ymm9, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2792]
vpternlogq ymm16, ymm1, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2528], ymm16
vmovdqa64 ymm1, ymm16
vpshufd ymm16, ymm2, 78
vpermq ymm17, ymm2, 255
vpsubq ymm16, ymm2, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3072]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm10, ymm2
vpternlogq ymm10, ymm19, ymm30, 0xD8
vpternlogq ymm10, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2824]
vpternlogq ymm16, ymm2, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2560], ymm16
vmovdqa64 ymm2, ymm16
vpshufd ymm16, ymm3, 78
vpermq ymm17, ymm3, 255
vpsubq ymm16, ymm3, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3104]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm11, ymm3
vpternlogq ymm11, ymm19, ymm30, 0xD8
vpternlogq ymm11, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2856]
vpternlogq ymm16, ymm3, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2592], ymm16
vmovdqa64 ymm3, ymm16
vpshufd ymm16, ymm4, 78
vpermq ymm17, ymm4, 255
vpsubq ymm16, ymm4, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3136]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm12, ymm4
vpternlogq ymm12, ymm19, ymm30, 0xD8
vpternlogq ymm12, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2888]
vpternlogq ymm16, ymm4, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2624], ymm16
vmovdqa64 ymm4, ymm16
vpshufd ymm16, ymm5, 78
vpermq ymm17, ymm5, 255
vpsubq ymm16, ymm5, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3168]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm13, ymm5
vpternlogq ymm13, ymm19, ymm30, 0xD8
vpternlogq ymm13, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2920]
vpternlogq ymm16, ymm5, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2656], ymm16
vmovdqa64 ymm5, ymm16
vpshufd ymm16, ymm6, 78
vpermq ymm17, ymm6, 255
vpsubq ymm16, ymm6, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3200]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm14, ymm6
vpternlogq ymm14, ymm19, ymm30, 0xD8
vpternlogq ymm14, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2952]
vpternlogq ymm16, ymm6, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2688], ymm16
vmovdqa64 ymm6, ymm16
vpshufd ymm16, ymm7, 78
vpermq ymm17, ymm7, 255
vpsubq ymm16, ymm7, ymm16
vpaddq ymm18, ymm17, ymm17
vpermq ymm16, ymm16, 0
vpandq ymm17, ymm17, ymm30
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm19, [rdi+3232]
vpsubq ymm16, ymm16, ymm17
vmovdqa64 ymm15, ymm7
vpternlogq ymm15, ymm19, ymm30, 0xD8
vpternlogq ymm15, ymm16, ymm28, 0xD8
vpbroadcastq ymm18, QWORD PTR [rdi+2984]
vpternlogq ymm16, ymm7, ymm27, 0xD8
vpternlogq ymm16, ymm18, ymm31, 0xD8
vmovdqu64 [rdi+2720], ymm16
vmovdqa64 ymm7, ymm16
call vg_p384_mul4_ifma
vmovdqu ymm11, YMMWORD PTR cnt2[rip]
vpshufd ymm8, ymm0, 78
vmovq xmm10, QWORD PTR [rdi+3024]
vmovdqu [rdi+3008], ymm0
vpsubq ymm0, ymm0, ymm8
vpsllvq ymm8, ymm0, ymm11
vmovdqu [rdi+2496], xmm10
vpaddq ymm0, ymm0, ymm8
vmovdqu [rdi+2752], ymm0
vpermq ymm0, ymm0, 117
vpaddq ymm0, ymm0, ymm10
vpshufd ymm8, ymm1, 78
vmovq xmm10, QWORD PTR [rdi+3056]
vmovdqu [rdi+3040], ymm1
vpsubq ymm1, ymm1, ymm8
vpsllvq ymm8, ymm1, ymm11
vmovdqu [rdi+2528], xmm10
vpaddq ymm1, ymm1, ymm8
vmovdqu [rdi+2784], ymm1
vpermq ymm1, ymm1, 117
vpaddq ymm1, ymm1, ymm10
vpshufd ymm8, ymm2, 78
vmovq xmm10, QWORD PTR [rdi+3088]
vmovdqu [rdi+3072], ymm2
vpsubq ymm2, ymm2, ymm8
vpsllvq ymm8, ymm2, ymm11
vmovdqu [rdi+2560], xmm10
vpaddq ymm2, ymm2, ymm8
vmovdqu [rdi+2816], ymm2
vpermq ymm2, ymm2, 117
vpaddq ymm2, ymm2, ymm10
vpshufd ymm8, ymm3, 78
vmovq xmm10, QWORD PTR [rdi+3120]
vmovdqu [rdi+3104], ymm3
vpsubq ymm3, ymm3, ymm8
vpsllvq ymm8, ymm3, ymm11
vmovdqu [rdi+2592], xmm10
vpaddq ymm3, ymm3, ymm8
vmovdqu [rdi+2848], ymm3
vpermq ymm3, ymm3, 117
vpaddq ymm3, ymm3, ymm10
vpshufd ymm8, ymm4, 78
vmovq xmm10, QWORD PTR [rdi+3152]
vmovdqu [rdi+3136], ymm4
vpsubq ymm4, ymm4, ymm8
vpsllvq ymm8, ymm4, ymm11
vmovdqu [rdi+2624], xmm10
vpaddq ymm4, ymm4, ymm8
vmovdqu [rdi+2880], ymm4
vpermq ymm4, ymm4, 117
vpaddq ymm4, ymm4, ymm10
vpshufd ymm8, ymm5, 78
vmovq xmm10, QWORD PTR [rdi+3184]
vmovdqu [rdi+3168], ymm5
vpsubq ymm5, ymm5, ymm8
vpsllvq ymm8, ymm5, ymm11
vmovdqu [rdi+2656], xmm10
vpaddq ymm5, ymm5, ymm8
vmovdqu [rdi+2912], ymm5
vpermq ymm5, ymm5, 117
vpaddq ymm5, ymm5, ymm10
vpshufd ymm8, ymm6, 78
vmovq xmm10, QWORD PTR [rdi+3216]
vmovdqu [rdi+3200], ymm6
vpsubq ymm6, ymm6, ymm8
vpsllvq ymm8, ymm6, ymm11
vmovdqu [rdi+2688], xmm10
vpaddq ymm6, ymm6, ymm8
vmovdqu [rdi+2944], ymm6
vpermq ymm6, ymm6, 117
vpaddq ymm6, ymm6, ymm10
vpshufd ymm8, ymm7, 78
vmovq xmm10, QWORD PTR [rdi+3248]
vmovdqu [rdi+3232], ymm7
vpsubq ymm7, ymm7, ymm8
vpsllvq ymm8, ymm7, ymm11
vmovdqu [rdi+2720], xmm10
vpaddq ymm7, ymm7, ymm8
vmovdqu [rdi+2976], ymm7
vpermq ymm7, ymm7, 117
vpaddq ymm7, ymm7, ymm10
ret
.globl o521
.p2align 5
o521:
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3680]
	vpsubq ymm0, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3712]
	vpsubq ymm1, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3744]
	vpsubq ymm2, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3776]
	vpsubq ymm3, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3808]
	vpsubq ymm4, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3840]
	vpsubq ymm5, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3872]
	vpsubq ymm6, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3904]
	vpsubq ymm7, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3936]
	vpsubq ymm8, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3968]
	vpsubq ymm9, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4000]
	vpsubq ymm10, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	call vg_p521_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm0, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm0, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm24, ymm29, 216
	vmovdqa64 ymm0, ymm23
	vpternlogq ymm0, ymm25, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm1, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm1, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm12, ymm23
	vpternlogq ymm12, ymm24, ymm29, 216
	vmovdqa64 ymm1, ymm23
	vpternlogq ymm1, ymm25, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm2, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm2, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm24, ymm29, 216
	vmovdqa64 ymm2, ymm23
	vpternlogq ymm2, ymm25, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm3, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm3, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm14, ymm23
	vpternlogq ymm14, ymm24, ymm29, 216
	vmovdqa64 ymm3, ymm23
	vpternlogq ymm3, ymm25, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm4, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm4, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm15, ymm23
	vpternlogq ymm15, ymm24, ymm29, 216
	vmovdqa64 ymm4, ymm23
	vpternlogq ymm4, ymm25, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm5, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm5, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm16, ymm23
	vpternlogq ymm16, ymm24, ymm29, 216
	vmovdqa64 ymm5, ymm23
	vpternlogq ymm5, ymm25, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm6, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm6, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm17, ymm23
	vpternlogq ymm17, ymm24, ymm29, 216
	vmovdqa64 ymm6, ymm23
	vpternlogq ymm6, ymm25, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm7, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm7, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm18, ymm23
	vpternlogq ymm18, ymm24, ymm29, 216
	vmovdqa64 ymm7, ymm23
	vpternlogq ymm7, ymm25, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm8, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm8, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm19, ymm23
	vpternlogq ymm19, ymm24, ymm29, 216
	vmovdqa64 ymm8, ymm23
	vpternlogq ymm8, ymm25, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm9, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm9, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm20, ymm23
	vpternlogq ymm20, ymm24, ymm29, 216
	vmovdqa64 ymm9, ymm23
	vpternlogq ymm9, ymm25, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm10, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm10, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm21, ymm23
	vpternlogq ymm21, ymm24, ymm29, 216
	vmovdqa64 ymm10, ymm23
	vpternlogq ymm10, ymm25, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	call vg_p521_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpaddq ymm22, ymm0, ymm0
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm0, 170
	vpermq ymm11, ymm0, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3680]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4384]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm24
	vpternlogq ymm0, ymm22, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vpternlogq ymm0, ymm24, ymm31, 216
	vpternlogq ymm11, ymm22, ymm29, 216
	vpternlogq ymm11, ymm24, ymm31, 216
	vpaddq ymm22, ymm1, ymm1
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm1, 170
	vpermq ymm12, ymm1, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3712]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4416]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm24
	vpternlogq ymm1, ymm22, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vpternlogq ymm1, ymm24, ymm31, 216
	vpternlogq ymm12, ymm22, ymm29, 216
	vpternlogq ymm12, ymm24, ymm31, 216
	vpaddq ymm22, ymm2, ymm2
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm2, 170
	vpermq ymm13, ymm2, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3744]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4448]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm24
	vpternlogq ymm2, ymm22, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vpternlogq ymm2, ymm24, ymm31, 216
	vpternlogq ymm13, ymm22, ymm29, 216
	vpternlogq ymm13, ymm24, ymm31, 216
	vpaddq ymm22, ymm3, ymm3
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm3, 170
	vpermq ymm14, ymm3, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3776]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4480]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm24
	vpternlogq ymm3, ymm22, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vpternlogq ymm3, ymm24, ymm31, 216
	vpternlogq ymm14, ymm22, ymm29, 216
	vpternlogq ymm14, ymm24, ymm31, 216
	vpaddq ymm22, ymm4, ymm4
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm4, 170
	vpermq ymm15, ymm4, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3808]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4512]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm24
	vpternlogq ymm4, ymm22, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vpternlogq ymm4, ymm24, ymm31, 216
	vpternlogq ymm15, ymm22, ymm29, 216
	vpternlogq ymm15, ymm24, ymm31, 216
	vpaddq ymm22, ymm5, ymm5
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm5, 170
	vpermq ymm16, ymm5, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3840]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4544]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm24
	vpternlogq ymm5, ymm22, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vpternlogq ymm5, ymm24, ymm31, 216
	vpternlogq ymm16, ymm22, ymm29, 216
	vpternlogq ymm16, ymm24, ymm31, 216
	vpaddq ymm22, ymm6, ymm6
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm6, 170
	vpermq ymm17, ymm6, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3872]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4576]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm24
	vpternlogq ymm6, ymm22, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vpternlogq ymm6, ymm24, ymm31, 216
	vpternlogq ymm17, ymm22, ymm29, 216
	vpternlogq ymm17, ymm24, ymm31, 216
	vpaddq ymm22, ymm7, ymm7
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm7, 170
	vpermq ymm18, ymm7, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3904]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4608]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm24
	vpternlogq ymm7, ymm22, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vpternlogq ymm7, ymm24, ymm31, 216
	vpternlogq ymm18, ymm22, ymm29, 216
	vpternlogq ymm18, ymm24, ymm31, 216
	vpaddq ymm22, ymm8, ymm8
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm8, 170
	vpermq ymm19, ymm8, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3936]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4640]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm24
	vpternlogq ymm8, ymm22, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vpternlogq ymm8, ymm24, ymm31, 216
	vpternlogq ymm19, ymm22, ymm29, 216
	vpternlogq ymm19, ymm24, ymm31, 216
	vpaddq ymm22, ymm9, ymm9
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm9, 170
	vpermq ymm20, ymm9, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3968]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4672]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm24
	vpternlogq ymm9, ymm22, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vpternlogq ymm9, ymm24, ymm31, 216
	vpternlogq ymm20, ymm22, ymm29, 216
	vpternlogq ymm20, ymm24, ymm31, 216
	vpaddq ymm22, ymm10, ymm10
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm10, 170
	vpermq ymm21, ymm10, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4000]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4704]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm24
	vpternlogq ymm10, ymm22, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	vpternlogq ymm10, ymm24, ymm31, 216
	vpternlogq ymm21, ymm22, ymm29, 216
	vpternlogq ymm21, ymm24, ymm31, 216
	call vg_p521_mul4_ifma
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 85
	vpsubq ymm23, ymm0, ymm22
	vpermq ymm24, ymm0, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm0, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm0, ymm23, ymm26
	vpaddq ymm11, ymm23, ymm26
	vpternlogq ymm11, ymm22, ymm28, 216
	vpternlogq ymm11, ymm25, ymm29, 216
	vpternlogq ymm11, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4384]
	vpternlogq ymm0, ymm26, ymm29, 216
	vpternlogq ymm0, ymm24, ymm28, 216
	vpternlogq ymm0, ymm23, ymm31, 216
	vpermq ymm22, ymm1, 85
	vpsubq ymm23, ymm1, ymm22
	vpermq ymm24, ymm1, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm1, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm1, ymm23, ymm26
	vpaddq ymm12, ymm23, ymm26
	vpternlogq ymm12, ymm22, ymm28, 216
	vpternlogq ymm12, ymm25, ymm29, 216
	vpternlogq ymm12, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4416]
	vpternlogq ymm1, ymm26, ymm29, 216
	vpternlogq ymm1, ymm24, ymm28, 216
	vpternlogq ymm1, ymm23, ymm31, 216
	vpermq ymm22, ymm2, 85
	vpsubq ymm23, ymm2, ymm22
	vpermq ymm24, ymm2, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm2, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm2, ymm23, ymm26
	vpaddq ymm13, ymm23, ymm26
	vpternlogq ymm13, ymm22, ymm28, 216
	vpternlogq ymm13, ymm25, ymm29, 216
	vpternlogq ymm13, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4448]
	vpternlogq ymm2, ymm26, ymm29, 216
	vpternlogq ymm2, ymm24, ymm28, 216
	vpternlogq ymm2, ymm23, ymm31, 216
	vpermq ymm22, ymm3, 85
	vpsubq ymm23, ymm3, ymm22
	vpermq ymm24, ymm3, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm3, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm3, ymm23, ymm26
	vpaddq ymm14, ymm23, ymm26
	vpternlogq ymm14, ymm22, ymm28, 216
	vpternlogq ymm14, ymm25, ymm29, 216
	vpternlogq ymm14, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4480]
	vpternlogq ymm3, ymm26, ymm29, 216
	vpternlogq ymm3, ymm24, ymm28, 216
	vpternlogq ymm3, ymm23, ymm31, 216
	vpermq ymm22, ymm4, 85
	vpsubq ymm23, ymm4, ymm22
	vpermq ymm24, ymm4, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm4, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm4, ymm23, ymm26
	vpaddq ymm15, ymm23, ymm26
	vpternlogq ymm15, ymm22, ymm28, 216
	vpternlogq ymm15, ymm25, ymm29, 216
	vpternlogq ymm15, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4512]
	vpternlogq ymm4, ymm26, ymm29, 216
	vpternlogq ymm4, ymm24, ymm28, 216
	vpternlogq ymm4, ymm23, ymm31, 216
	vpermq ymm22, ymm5, 85
	vpsubq ymm23, ymm5, ymm22
	vpermq ymm24, ymm5, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm5, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm5, ymm23, ymm26
	vpaddq ymm16, ymm23, ymm26
	vpternlogq ymm16, ymm22, ymm28, 216
	vpternlogq ymm16, ymm25, ymm29, 216
	vpternlogq ymm16, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4544]
	vpternlogq ymm5, ymm26, ymm29, 216
	vpternlogq ymm5, ymm24, ymm28, 216
	vpternlogq ymm5, ymm23, ymm31, 216
	vpermq ymm22, ymm6, 85
	vpsubq ymm23, ymm6, ymm22
	vpermq ymm24, ymm6, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm6, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm6, ymm23, ymm26
	vpaddq ymm17, ymm23, ymm26
	vpternlogq ymm17, ymm22, ymm28, 216
	vpternlogq ymm17, ymm25, ymm29, 216
	vpternlogq ymm17, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4576]
	vpternlogq ymm6, ymm26, ymm29, 216
	vpternlogq ymm6, ymm24, ymm28, 216
	vpternlogq ymm6, ymm23, ymm31, 216
	vpermq ymm22, ymm7, 85
	vpsubq ymm23, ymm7, ymm22
	vpermq ymm24, ymm7, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm7, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm7, ymm23, ymm26
	vpaddq ymm18, ymm23, ymm26
	vpternlogq ymm18, ymm22, ymm28, 216
	vpternlogq ymm18, ymm25, ymm29, 216
	vpternlogq ymm18, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4608]
	vpternlogq ymm7, ymm26, ymm29, 216
	vpternlogq ymm7, ymm24, ymm28, 216
	vpternlogq ymm7, ymm23, ymm31, 216
	vpermq ymm22, ymm8, 85
	vpsubq ymm23, ymm8, ymm22
	vpermq ymm24, ymm8, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm8, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm8, ymm23, ymm26
	vpaddq ymm19, ymm23, ymm26
	vpternlogq ymm19, ymm22, ymm28, 216
	vpternlogq ymm19, ymm25, ymm29, 216
	vpternlogq ymm19, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4640]
	vpternlogq ymm8, ymm26, ymm29, 216
	vpternlogq ymm8, ymm24, ymm28, 216
	vpternlogq ymm8, ymm23, ymm31, 216
	vpermq ymm22, ymm9, 85
	vpsubq ymm23, ymm9, ymm22
	vpermq ymm24, ymm9, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm9, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm9, ymm23, ymm26
	vpaddq ymm20, ymm23, ymm26
	vpternlogq ymm20, ymm22, ymm28, 216
	vpternlogq ymm20, ymm25, ymm29, 216
	vpternlogq ymm20, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4672]
	vpternlogq ymm9, ymm26, ymm29, 216
	vpternlogq ymm9, ymm24, ymm28, 216
	vpternlogq ymm9, ymm23, ymm31, 216
	vpermq ymm22, ymm10, 85
	vpsubq ymm23, ymm10, ymm22
	vpermq ymm24, ymm10, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm10, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm10, ymm23, ymm26
	vpaddq ymm21, ymm23, ymm26
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm25, ymm29, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4704]
	vpternlogq ymm10, ymm26, ymm29, 216
	vpternlogq ymm10, ymm24, ymm28, 216
	vpternlogq ymm10, ymm23, ymm31, 216
	call vg_p521_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 255
	vpermq ymm23, ymm0, 85
	vpsubq ymm23, ymm0, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm0, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm0, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm23
	vpermq ymm22, ymm1, 255
	vpermq ymm23, ymm1, 85
	vpsubq ymm23, ymm1, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm1, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm1, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm23
	vpermq ymm22, ymm2, 255
	vpermq ymm23, ymm2, 85
	vpsubq ymm23, ymm2, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm2, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm2, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm23
	vpermq ymm22, ymm3, 255
	vpermq ymm23, ymm3, 85
	vpsubq ymm23, ymm3, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm3, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm3, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm23
	vpermq ymm22, ymm4, 255
	vpermq ymm23, ymm4, 85
	vpsubq ymm23, ymm4, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm4, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm4, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm23
	vpermq ymm22, ymm5, 255
	vpermq ymm23, ymm5, 85
	vpsubq ymm23, ymm5, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm5, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm5, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm23
	vpermq ymm22, ymm6, 255
	vpermq ymm23, ymm6, 85
	vpsubq ymm23, ymm6, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm6, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm6, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm23
	vpermq ymm22, ymm7, 255
	vpermq ymm23, ymm7, 85
	vpsubq ymm23, ymm7, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm7, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm7, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm23
	vpermq ymm22, ymm8, 255
	vpermq ymm23, ymm8, 85
	vpsubq ymm23, ymm8, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm8, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm8, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm23
	vpermq ymm22, ymm9, 255
	vpermq ymm23, ymm9, 85
	vpsubq ymm23, ymm9, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm9, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm9, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm23
	vpermq ymm22, ymm10, 255
	vpermq ymm23, ymm10, 85
	vpsubq ymm23, ymm10, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm10, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm10, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm23
	ret
.globl n521
.p2align 5
n521:
vpbroadcastq ymm0, QWORD PTR [rdi+3696]
vmovdqu64 ymm11, [rdi+3328]
vpbroadcastq ymm1, QWORD PTR [rdi+3728]
vmovdqu64 ymm12, [rdi+3360]
vpbroadcastq ymm2, QWORD PTR [rdi+3760]
vmovdqu64 ymm13, [rdi+3392]
vpbroadcastq ymm3, QWORD PTR [rdi+3792]
vmovdqu64 ymm14, [rdi+3424]
vpbroadcastq ymm4, QWORD PTR [rdi+3824]
vmovdqu64 ymm15, [rdi+3456]
vpbroadcastq ymm5, QWORD PTR [rdi+3856]
vmovdqu64 ymm16, [rdi+3488]
vpbroadcastq ymm6, QWORD PTR [rdi+3888]
vmovdqu64 ymm17, [rdi+3520]
vpbroadcastq ymm7, QWORD PTR [rdi+3920]
vmovdqu64 ymm18, [rdi+3552]
vpbroadcastq ymm8, QWORD PTR [rdi+3952]
vmovdqu64 ymm19, [rdi+3584]
vpbroadcastq ymm9, QWORD PTR [rdi+3984]
vmovdqu64 ymm20, [rdi+3616]
vpbroadcastq ymm10, QWORD PTR [rdi+4016]
vmovdqu64 ymm21, [rdi+3648]
call vg_p521_mul4_ifma
vmovdqu64 ymm30, YMMWORD PTR msk2[rip]
vmovdqu64 ymm29, YMMWORD PTR msk6[rip]
vpermq ymm22, ymm0, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3704]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3680]
vmovdqu64 [rdi+4384], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm11, ymm22
vpternlogq ymm22, ymm0, ymm30, 0xD8
vpternlogq ymm11, ymm24, ymm29, 0xD8
vmovdqa64 ymm0, ymm22
vpermq ymm22, ymm1, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3736]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3712]
vmovdqu64 [rdi+4416], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm12, ymm22
vpternlogq ymm22, ymm1, ymm30, 0xD8
vpternlogq ymm12, ymm24, ymm29, 0xD8
vmovdqa64 ymm1, ymm22
vpermq ymm22, ymm2, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3768]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3744]
vmovdqu64 [rdi+4448], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm13, ymm22
vpternlogq ymm22, ymm2, ymm30, 0xD8
vpternlogq ymm13, ymm24, ymm29, 0xD8
vmovdqa64 ymm2, ymm22
vpermq ymm22, ymm3, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3800]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3776]
vmovdqu64 [rdi+4480], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm14, ymm22
vpternlogq ymm22, ymm3, ymm30, 0xD8
vpternlogq ymm14, ymm24, ymm29, 0xD8
vmovdqa64 ymm3, ymm22
vpermq ymm22, ymm4, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3832]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3808]
vmovdqu64 [rdi+4512], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm15, ymm22
vpternlogq ymm22, ymm4, ymm30, 0xD8
vpternlogq ymm15, ymm24, ymm29, 0xD8
vmovdqa64 ymm4, ymm22
vpermq ymm22, ymm5, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3864]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3840]
vmovdqu64 [rdi+4544], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm16, ymm22
vpternlogq ymm22, ymm5, ymm30, 0xD8
vpternlogq ymm16, ymm24, ymm29, 0xD8
vmovdqa64 ymm5, ymm22
vpermq ymm22, ymm6, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3896]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3872]
vmovdqu64 [rdi+4576], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm17, ymm22
vpternlogq ymm22, ymm6, ymm30, 0xD8
vpternlogq ymm17, ymm24, ymm29, 0xD8
vmovdqa64 ymm6, ymm22
vpermq ymm22, ymm7, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3928]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3904]
vmovdqu64 [rdi+4608], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm18, ymm22
vpternlogq ymm22, ymm7, ymm30, 0xD8
vpternlogq ymm18, ymm24, ymm29, 0xD8
vmovdqa64 ymm7, ymm22
vpermq ymm22, ymm8, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3960]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3936]
vmovdqu64 [rdi+4640], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm19, ymm22
vpternlogq ymm22, ymm8, ymm30, 0xD8
vpternlogq ymm19, ymm24, ymm29, 0xD8
vmovdqa64 ymm8, ymm22
vpermq ymm22, ymm9, 0
vpbroadcastq ymm23, QWORD PTR [rdi+3992]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+3968]
vmovdqu64 [rdi+4672], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm20, ymm22
vpternlogq ymm22, ymm9, ymm30, 0xD8
vpternlogq ymm20, ymm24, ymm29, 0xD8
vmovdqa64 ymm9, ymm22
vpermq ymm22, ymm10, 0
vpbroadcastq ymm23, QWORD PTR [rdi+4024]
vpaddq ymm22, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+4000]
vmovdqu64 [rdi+4704], ymm22
vpaddq ymm22, ymm22, ymm22
vmovdqa64 ymm21, ymm22
vpternlogq ymm22, ymm10, ymm30, 0xD8
vpternlogq ymm21, ymm24, ymm29, 0xD8
vmovdqa64 ymm10, ymm22
call vg_p521_mul4_ifma
vmovdqu64 ymm30, YMMWORD PTR msk2[rip]
vmovdqu64 ymm31, YMMWORD PTR msk1[rip]
vmovdqu64 ymm28, YMMWORD PTR msk8[rip]
vpaddq ymm22, ymm0, ymm0
vpbroadcastq ymm23, QWORD PTR [rdi+4040]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm0, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4384]
vmovdqa64 ymm11, ymm0
vmovdqu64 ymm25, [rdi+3680]
vmovdqu64 [rdi+4384], ymm0
vpternlogq ymm0, ymm24, ymm31, 0xD8
vpternlogq ymm0, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm1, ymm1
vpbroadcastq ymm23, QWORD PTR [rdi+4072]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm1, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4416]
vmovdqa64 ymm12, ymm1
vmovdqu64 ymm25, [rdi+3712]
vmovdqu64 [rdi+4416], ymm1
vpternlogq ymm1, ymm24, ymm31, 0xD8
vpternlogq ymm1, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm2, ymm2
vpbroadcastq ymm23, QWORD PTR [rdi+4104]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm2, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4448]
vmovdqa64 ymm13, ymm2
vmovdqu64 ymm25, [rdi+3744]
vmovdqu64 [rdi+4448], ymm2
vpternlogq ymm2, ymm24, ymm31, 0xD8
vpternlogq ymm2, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm3, ymm3
vpbroadcastq ymm23, QWORD PTR [rdi+4136]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm3, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4480]
vmovdqa64 ymm14, ymm3
vmovdqu64 ymm25, [rdi+3776]
vmovdqu64 [rdi+4480], ymm3
vpternlogq ymm3, ymm24, ymm31, 0xD8
vpternlogq ymm3, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm4, ymm4
vpbroadcastq ymm23, QWORD PTR [rdi+4168]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm4, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4512]
vmovdqa64 ymm15, ymm4
vmovdqu64 ymm25, [rdi+3808]
vmovdqu64 [rdi+4512], ymm4
vpternlogq ymm4, ymm24, ymm31, 0xD8
vpternlogq ymm4, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm5, ymm5
vpbroadcastq ymm23, QWORD PTR [rdi+4200]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm5, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4544]
vmovdqa64 ymm16, ymm5
vmovdqu64 ymm25, [rdi+3840]
vmovdqu64 [rdi+4544], ymm5
vpternlogq ymm5, ymm24, ymm31, 0xD8
vpternlogq ymm5, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm6, ymm6
vpbroadcastq ymm23, QWORD PTR [rdi+4232]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm6, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4576]
vmovdqa64 ymm17, ymm6
vmovdqu64 ymm25, [rdi+3872]
vmovdqu64 [rdi+4576], ymm6
vpternlogq ymm6, ymm24, ymm31, 0xD8
vpternlogq ymm6, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm7, ymm7
vpbroadcastq ymm23, QWORD PTR [rdi+4264]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm7, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4608]
vmovdqa64 ymm18, ymm7
vmovdqu64 ymm25, [rdi+3904]
vmovdqu64 [rdi+4608], ymm7
vpternlogq ymm7, ymm24, ymm31, 0xD8
vpternlogq ymm7, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm8, ymm8
vpbroadcastq ymm23, QWORD PTR [rdi+4296]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm8, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4640]
vmovdqa64 ymm19, ymm8
vmovdqu64 ymm25, [rdi+3936]
vmovdqu64 [rdi+4640], ymm8
vpternlogq ymm8, ymm24, ymm31, 0xD8
vpternlogq ymm8, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm9, ymm9
vpbroadcastq ymm23, QWORD PTR [rdi+4328]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm9, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4672]
vmovdqa64 ymm20, ymm9
vmovdqu64 ymm25, [rdi+3968]
vmovdqu64 [rdi+4672], ymm9
vpternlogq ymm9, ymm24, ymm31, 0xD8
vpternlogq ymm9, ymm25, ymm28, 0xD8
vpaddq ymm22, ymm10, ymm10
vpbroadcastq ymm23, QWORD PTR [rdi+4360]
vpsubq ymm22, ymm22, ymm23
vpternlogq ymm10, ymm22, ymm30, 0xD8
vmovdqu64 ymm24, [rdi+4704]
vmovdqa64 ymm21, ymm10
vmovdqu64 ymm25, [rdi+4000]
vmovdqu64 [rdi+4704], ymm10
vpternlogq ymm10, ymm24, ymm31, 0xD8
vpternlogq ymm10, ymm25, ymm28, 0xD8
call vg_p521_mul4_ifma
vmovdqu64 ymm30, YMMWORD PTR msk2[rip]
vmovdqu64 ymm31, YMMWORD PTR msk1[rip]
vmovdqu64 ymm28, YMMWORD PTR msk8[rip]
vmovdqu64 ymm27, YMMWORD PTR msk4[rip]
vpshufd ymm22, ymm0, 78
vpermq ymm23, ymm0, 255
vpsubq ymm22, ymm0, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4384]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm11, ymm0
vpternlogq ymm11, ymm25, ymm30, 0xD8
vpternlogq ymm11, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4040]
vpternlogq ymm22, ymm0, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3680], ymm22
vmovdqa64 ymm0, ymm22
vpshufd ymm22, ymm1, 78
vpermq ymm23, ymm1, 255
vpsubq ymm22, ymm1, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4416]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm12, ymm1
vpternlogq ymm12, ymm25, ymm30, 0xD8
vpternlogq ymm12, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4072]
vpternlogq ymm22, ymm1, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3712], ymm22
vmovdqa64 ymm1, ymm22
vpshufd ymm22, ymm2, 78
vpermq ymm23, ymm2, 255
vpsubq ymm22, ymm2, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4448]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm13, ymm2
vpternlogq ymm13, ymm25, ymm30, 0xD8
vpternlogq ymm13, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4104]
vpternlogq ymm22, ymm2, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3744], ymm22
vmovdqa64 ymm2, ymm22
vpshufd ymm22, ymm3, 78
vpermq ymm23, ymm3, 255
vpsubq ymm22, ymm3, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4480]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm14, ymm3
vpternlogq ymm14, ymm25, ymm30, 0xD8
vpternlogq ymm14, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4136]
vpternlogq ymm22, ymm3, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3776], ymm22
vmovdqa64 ymm3, ymm22
vpshufd ymm22, ymm4, 78
vpermq ymm23, ymm4, 255
vpsubq ymm22, ymm4, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4512]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm15, ymm4
vpternlogq ymm15, ymm25, ymm30, 0xD8
vpternlogq ymm15, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4168]
vpternlogq ymm22, ymm4, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3808], ymm22
vmovdqa64 ymm4, ymm22
vpshufd ymm22, ymm5, 78
vpermq ymm23, ymm5, 255
vpsubq ymm22, ymm5, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4544]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm16, ymm5
vpternlogq ymm16, ymm25, ymm30, 0xD8
vpternlogq ymm16, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4200]
vpternlogq ymm22, ymm5, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3840], ymm22
vmovdqa64 ymm5, ymm22
vpshufd ymm22, ymm6, 78
vpermq ymm23, ymm6, 255
vpsubq ymm22, ymm6, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4576]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm17, ymm6
vpternlogq ymm17, ymm25, ymm30, 0xD8
vpternlogq ymm17, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4232]
vpternlogq ymm22, ymm6, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3872], ymm22
vmovdqa64 ymm6, ymm22
vpshufd ymm22, ymm7, 78
vpermq ymm23, ymm7, 255
vpsubq ymm22, ymm7, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4608]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm18, ymm7
vpternlogq ymm18, ymm25, ymm30, 0xD8
vpternlogq ymm18, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4264]
vpternlogq ymm22, ymm7, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3904], ymm22
vmovdqa64 ymm7, ymm22
vpshufd ymm22, ymm8, 78
vpermq ymm23, ymm8, 255
vpsubq ymm22, ymm8, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4640]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm19, ymm8
vpternlogq ymm19, ymm25, ymm30, 0xD8
vpternlogq ymm19, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4296]
vpternlogq ymm22, ymm8, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3936], ymm22
vmovdqa64 ymm8, ymm22
vpshufd ymm22, ymm9, 78
vpermq ymm23, ymm9, 255
vpsubq ymm22, ymm9, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4672]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm20, ymm9
vpternlogq ymm20, ymm25, ymm30, 0xD8
vpternlogq ymm20, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4328]
vpternlogq ymm22, ymm9, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+3968], ymm22
vmovdqa64 ymm9, ymm22
vpshufd ymm22, ymm10, 78
vpermq ymm23, ymm10, 255
vpsubq ymm22, ymm10, ymm22
vpaddq ymm24, ymm23, ymm23
vpermq ymm22, ymm22, 0
vpandq ymm23, ymm23, ymm30
vpsubq ymm22, ymm22, ymm24
vmovdqu64 ymm25, [rdi+4704]
vpsubq ymm22, ymm22, ymm23
vmovdqa64 ymm21, ymm10
vpternlogq ymm21, ymm25, ymm30, 0xD8
vpternlogq ymm21, ymm22, ymm28, 0xD8
vpbroadcastq ymm24, QWORD PTR [rdi+4360]
vpternlogq ymm22, ymm10, ymm27, 0xD8
vpternlogq ymm22, ymm24, ymm31, 0xD8
vmovdqu64 [rdi+4000], ymm22
vmovdqa64 ymm10, ymm22
call vg_p521_mul4_ifma
vmovdqu ymm14, YMMWORD PTR cnt2[rip]
vpshufd ymm11, ymm0, 78
vmovq xmm13, QWORD PTR [rdi+4400]
vmovdqu [rdi+4384], ymm0
vpsubq ymm0, ymm0, ymm11
vpsllvq ymm11, ymm0, ymm14
vmovdqu [rdi+3680], xmm13
vpaddq ymm0, ymm0, ymm11
vmovdqu [rdi+4032], ymm0
vpermq ymm0, ymm0, 117
vpaddq ymm0, ymm0, ymm13
vpshufd ymm11, ymm1, 78
vmovq xmm13, QWORD PTR [rdi+4432]
vmovdqu [rdi+4416], ymm1
vpsubq ymm1, ymm1, ymm11
vpsllvq ymm11, ymm1, ymm14
vmovdqu [rdi+3712], xmm13
vpaddq ymm1, ymm1, ymm11
vmovdqu [rdi+4064], ymm1
vpermq ymm1, ymm1, 117
vpaddq ymm1, ymm1, ymm13
vpshufd ymm11, ymm2, 78
vmovq xmm13, QWORD PTR [rdi+4464]
vmovdqu [rdi+4448], ymm2
vpsubq ymm2, ymm2, ymm11
vpsllvq ymm11, ymm2, ymm14
vmovdqu [rdi+3744], xmm13
vpaddq ymm2, ymm2, ymm11
vmovdqu [rdi+4096], ymm2
vpermq ymm2, ymm2, 117
vpaddq ymm2, ymm2, ymm13
vpshufd ymm11, ymm3, 78
vmovq xmm13, QWORD PTR [rdi+4496]
vmovdqu [rdi+4480], ymm3
vpsubq ymm3, ymm3, ymm11
vpsllvq ymm11, ymm3, ymm14
vmovdqu [rdi+3776], xmm13
vpaddq ymm3, ymm3, ymm11
vmovdqu [rdi+4128], ymm3
vpermq ymm3, ymm3, 117
vpaddq ymm3, ymm3, ymm13
vpshufd ymm11, ymm4, 78
vmovq xmm13, QWORD PTR [rdi+4528]
vmovdqu [rdi+4512], ymm4
vpsubq ymm4, ymm4, ymm11
vpsllvq ymm11, ymm4, ymm14
vmovdqu [rdi+3808], xmm13
vpaddq ymm4, ymm4, ymm11
vmovdqu [rdi+4160], ymm4
vpermq ymm4, ymm4, 117
vpaddq ymm4, ymm4, ymm13
vpshufd ymm11, ymm5, 78
vmovq xmm13, QWORD PTR [rdi+4560]
vmovdqu [rdi+4544], ymm5
vpsubq ymm5, ymm5, ymm11
vpsllvq ymm11, ymm5, ymm14
vmovdqu [rdi+3840], xmm13
vpaddq ymm5, ymm5, ymm11
vmovdqu [rdi+4192], ymm5
vpermq ymm5, ymm5, 117
vpaddq ymm5, ymm5, ymm13
vpshufd ymm11, ymm6, 78
vmovq xmm13, QWORD PTR [rdi+4592]
vmovdqu [rdi+4576], ymm6
vpsubq ymm6, ymm6, ymm11
vpsllvq ymm11, ymm6, ymm14
vmovdqu [rdi+3872], xmm13
vpaddq ymm6, ymm6, ymm11
vmovdqu [rdi+4224], ymm6
vpermq ymm6, ymm6, 117
vpaddq ymm6, ymm6, ymm13
vpshufd ymm11, ymm7, 78
vmovq xmm13, QWORD PTR [rdi+4624]
vmovdqu [rdi+4608], ymm7
vpsubq ymm7, ymm7, ymm11
vpsllvq ymm11, ymm7, ymm14
vmovdqu [rdi+3904], xmm13
vpaddq ymm7, ymm7, ymm11
vmovdqu [rdi+4256], ymm7
vpermq ymm7, ymm7, 117
vpaddq ymm7, ymm7, ymm13
vpshufd ymm11, ymm8, 78
vmovq xmm13, QWORD PTR [rdi+4656]
vmovdqu [rdi+4640], ymm8
vpsubq ymm8, ymm8, ymm11
vpsllvq ymm11, ymm8, ymm14
vmovdqu [rdi+3936], xmm13
vpaddq ymm8, ymm8, ymm11
vmovdqu [rdi+4288], ymm8
vpermq ymm8, ymm8, 117
vpaddq ymm8, ymm8, ymm13
vpshufd ymm11, ymm9, 78
vmovq xmm13, QWORD PTR [rdi+4688]
vmovdqu [rdi+4672], ymm9
vpsubq ymm9, ymm9, ymm11
vpsllvq ymm11, ymm9, ymm14
vmovdqu [rdi+3968], xmm13
vpaddq ymm9, ymm9, ymm11
vmovdqu [rdi+4320], ymm9
vpermq ymm9, ymm9, 117
vpaddq ymm9, ymm9, ymm13
vpshufd ymm11, ymm10, 78
vmovq xmm13, QWORD PTR [rdi+4720]
vmovdqu [rdi+4704], ymm10
vpsubq ymm10, ymm10, ymm11
vpsllvq ymm11, ymm10, ymm14
vmovdqu [rdi+4000], xmm13
vpaddq ymm10, ymm10, ymm11
vmovdqu [rdi+4352], ymm10
vpermq ymm10, ymm10, 117
vpaddq ymm10, ymm10, ymm13
ret
.section .rodata
.p2align 5
cnt: .quad 64,64,1,1
cnt2: .quad 0,0,1,1
msk1: .quad -1,0,0,0
msk2: .quad 0,-1,0,0
msk4: .quad 0,0,-1,0
msk8: .quad 0,0,0,-1
msk6: .quad 0,-1,-1,0
.section .note.GNU-stack,"",@progbits
