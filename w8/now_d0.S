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
.globl vg_p384_double_ifma 
.p2align 5
vg_p384_double_ifma:
	call vg_p384_sqr4_ifma
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm8, ymm0, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2496]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm0, ymm0, ymm8
	vpsubq ymm0, ymm0, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm8, ymm1, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2528]
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm1, ymm1, ymm8
	vpsubq ymm1, ymm1, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm8, ymm2, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2560]
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm2, ymm2, ymm8
	vpsubq ymm2, ymm2, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm8, ymm3, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2592]
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm3, ymm3, ymm8
	vpsubq ymm3, ymm3, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm8, ymm4, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2624]
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm4, ymm4, ymm8
	vpsubq ymm4, ymm4, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm8, ymm5, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2656]
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm5, ymm5, ymm8
	vpsubq ymm5, ymm5, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm8, ymm6, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2688]
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm6, ymm6, ymm8
	vpsubq ymm6, ymm6, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm8, ymm7, 85
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2720]
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpandq ymm8, ymm8, ymm30
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm7, ymm7, ymm8
	vpsubq ymm7, ymm7, ymm9
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	call vg_p384_sqr4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2752]
	vpermq ymm10, ymm0, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm0, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2496]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2784]
	vpermq ymm10, ymm1, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm1, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2528]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm2, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm2, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2560]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2848]
	vpermq ymm10, ymm3, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm3, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2592]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2880]
	vpermq ymm10, ymm4, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm4, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2624]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2912]
	vpermq ymm10, ymm5, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm5, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2656]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2944]
	vpermq ymm10, ymm6, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm6, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2688]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm8
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2976]
	vpermq ymm10, ymm7, 85
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm7, ymm14
	vpermq ymm11, ymm11, 0
	vpermq ymm8, ymm8, 170
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2720]
	vpsllq ymm13, ymm10, 3
	vpsubq ymm8, ymm8, ymm10
	vpandq ymm12, ymm12, ymm30
	vpaddq ymm13, ymm13, ymm11
	vpaddq ymm9, ymm8, ymm8
	vpsubq ymm13, ymm13, ymm12
	vpaddq ymm8, ymm9, ymm9
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm13
	vpandq ymm9, ymm9, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpandq ymm14, ymm14, ymm29
	vpaddq ymm8, ymm8, ymm9
	vpaddq ymm8, ymm8, ymm14
	vpternlogq ymm8, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm8
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm8
	call vg_p384_sqr4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm8, ymm0, 2
	vpermq ymm9, ymm0, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3008]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm0, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqa64 ymm0, ymm11
	vpermq ymm8, ymm1, 2
	vpermq ymm9, ymm1, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3040]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm1, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqa64 ymm1, ymm11
	vpermq ymm8, ymm2, 2
	vpermq ymm9, ymm2, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm2, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqa64 ymm2, ymm11
	vpermq ymm8, ymm3, 2
	vpermq ymm9, ymm3, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3104]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm3, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqa64 ymm3, ymm11
	vpermq ymm8, ymm4, 2
	vpermq ymm9, ymm4, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3136]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm4, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqa64 ymm4, ymm11
	vpermq ymm8, ymm5, 2
	vpermq ymm9, ymm5, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3168]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm5, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqa64 ymm5, ymm11
	vpermq ymm8, ymm6, 2
	vpermq ymm9, ymm6, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3200]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm6, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqa64 ymm6, ymm11
	vpermq ymm8, ymm7, 2
	vpermq ymm9, ymm7, 87
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3232]
	vpsubq ymm8, ymm8, ymm9
	vpsubq ymm11, ymm8, ymm10
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm8, ymm10, ymm10
	vpaddq ymm10, ymm10, ymm8
	vpternlogq ymm11, ymm10, ymm29, 216
	vpternlogq ymm7, ymm11, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqa64 ymm7, ymm11
	ret
.globl vg_p521_double_ifma
.p2align 5
vg_p521_double_ifma:
	call vg_p521_sqr4_ifma
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm11, ymm0, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm0, ymm0, ymm11
	vpsubq ymm0, ymm0, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm11, ymm1, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm1, ymm1, ymm11
	vpsubq ymm1, ymm1, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm11, ymm2, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm2, ymm2, ymm11
	vpsubq ymm2, ymm2, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm11, ymm3, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm3, ymm3, ymm11
	vpsubq ymm3, ymm3, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm11, ymm4, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm4, ymm4, ymm11
	vpsubq ymm4, ymm4, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm11, ymm5, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm5, ymm5, ymm11
	vpsubq ymm5, ymm5, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm11, ymm6, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm6, ymm6, ymm11
	vpsubq ymm6, ymm6, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm11, ymm7, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm7, ymm7, ymm11
	vpsubq ymm7, ymm7, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm11, ymm8, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpsubq ymm8, ymm8, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm11, ymm9, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm9, ymm9, ymm11
	vpsubq ymm9, ymm9, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm11, ymm10, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	call vg_p521_sqr4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4032]
	vpermq ymm13, ymm0, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm0, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3680]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4064]
	vpermq ymm13, ymm1, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm1, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm2, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm2, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3744]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4128]
	vpermq ymm13, ymm3, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm3, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3776]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4160]
	vpermq ymm13, ymm4, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm4, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3808]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4192]
	vpermq ymm13, ymm5, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm5, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3840]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4224]
	vpermq ymm13, ymm6, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm6, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3872]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4256]
	vpermq ymm13, ymm7, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm7, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3904]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4288]
	vpermq ymm13, ymm8, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm8, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3936]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm8, ymm30, 216
	vmovdqa64 ymm8, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4320]
	vpermq ymm13, ymm9, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm9, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3968]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm9, ymm30, 216
	vmovdqa64 ymm9, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4352]
	vpermq ymm13, ymm10, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm10, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4000]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm10, ymm30, 216
	vmovdqa64 ymm10, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm11
	call vg_p521_sqr4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm11, ymm0, 2
	vpermq ymm12, ymm0, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm0, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqa64 ymm0, ymm14
	vpermq ymm11, ymm1, 2
	vpermq ymm12, ymm1, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm1, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqa64 ymm1, ymm14
	vpermq ymm11, ymm2, 2
	vpermq ymm12, ymm2, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm2, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqa64 ymm2, ymm14
	vpermq ymm11, ymm3, 2
	vpermq ymm12, ymm3, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqa64 ymm3, ymm14
	vpermq ymm11, ymm4, 2
	vpermq ymm12, ymm4, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm4, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqa64 ymm4, ymm14
	vpermq ymm11, ymm5, 2
	vpermq ymm12, ymm5, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm5, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqa64 ymm5, ymm14
	vpermq ymm11, ymm6, 2
	vpermq ymm12, ymm6, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqa64 ymm6, ymm14
	vpermq ymm11, ymm7, 2
	vpermq ymm12, ymm7, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm7, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqa64 ymm7, ymm14
	vpermq ymm11, ymm8, 2
	vpermq ymm12, ymm8, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm8, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqa64 ymm8, ymm14
	vpermq ymm11, ymm9, 2
	vpermq ymm12, ymm9, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm9, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqa64 ymm9, ymm14
	vpermq ymm11, ymm10, 2
	vpermq ymm12, ymm10, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm10, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqa64 ymm10, ymm14
	ret
.globl nd384
.p2align 5
nd384:
call vg_p384_sqr4_ifma
vpermq ymm8, ymm0, 85
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vpsubq ymm0{k4}, ymm0, ymm8
vpsubq ymm0{k5}, ymm0, YMMWORD PTR [rdi+2496]
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpermq ymm8, ymm1, 85
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vpsubq ymm1{k4}, ymm1, ymm8
vpsubq ymm1{k5}, ymm1, YMMWORD PTR [rdi+2528]
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpermq ymm8, ymm2, 85
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vpsubq ymm2{k4}, ymm2, ymm8
vpsubq ymm2{k5}, ymm2, YMMWORD PTR [rdi+2560]
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpermq ymm8, ymm3, 85
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vpsubq ymm3{k4}, ymm3, ymm8
vpsubq ymm3{k5}, ymm3, YMMWORD PTR [rdi+2592]
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpermq ymm8, ymm4, 85
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vpsubq ymm4{k4}, ymm4, ymm8
vpsubq ymm4{k5}, ymm4, YMMWORD PTR [rdi+2624]
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpermq ymm8, ymm5, 85
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vpsubq ymm5{k4}, ymm5, ymm8
vpsubq ymm5{k5}, ymm5, YMMWORD PTR [rdi+2656]
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpermq ymm8, ymm6, 85
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vpsubq ymm6{k4}, ymm6, ymm8
vpsubq ymm6{k5}, ymm6, YMMWORD PTR [rdi+2688]
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpermq ymm8, ymm7, 85
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpsubq ymm7{k4}, ymm7, ymm8
vpsubq ymm7{k5}, ymm7, YMMWORD PTR [rdi+2720]
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
call vg_p384_sqr4_ifma
vmovdqu64 ymm14, YMMWORD PTR [rdi+2752]
vpermq ymm10, ymm0, 85
vpermq ymm11, YMMWORD PTR [rdi+3008], 0
vpsubq ymm8, ymm0, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2496]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3008], ymm13
vpsubq ymm0{k3}, ymm8, ymm11
vpaddq ymm0{k2}, ymm0, ymm9
vpaddq ymm0{k1}, ymm0, ymm14
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vmovdqu64 ymm14, YMMWORD PTR [rdi+2784]
vpermq ymm10, ymm1, 85
vpermq ymm11, YMMWORD PTR [rdi+3040], 0
vpsubq ymm8, ymm1, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2528]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3040], ymm13
vpsubq ymm1{k3}, ymm8, ymm11
vpaddq ymm1{k2}, ymm1, ymm9
vpaddq ymm1{k1}, ymm1, ymm14
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vmovdqu64 ymm14, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm2, 85
vpermq ymm11, YMMWORD PTR [rdi+3072], 0
vpsubq ymm8, ymm2, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2560]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3072], ymm13
vpsubq ymm2{k3}, ymm8, ymm11
vpaddq ymm2{k2}, ymm2, ymm9
vpaddq ymm2{k1}, ymm2, ymm14
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vmovdqu64 ymm14, YMMWORD PTR [rdi+2848]
vpermq ymm10, ymm3, 85
vpermq ymm11, YMMWORD PTR [rdi+3104], 0
vpsubq ymm8, ymm3, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2592]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3104], ymm13
vpsubq ymm3{k3}, ymm8, ymm11
vpaddq ymm3{k2}, ymm3, ymm9
vpaddq ymm3{k1}, ymm3, ymm14
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vmovdqu64 ymm14, YMMWORD PTR [rdi+2880]
vpermq ymm10, ymm4, 85
vpermq ymm11, YMMWORD PTR [rdi+3136], 0
vpsubq ymm8, ymm4, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2624]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3136], ymm13
vpsubq ymm4{k3}, ymm8, ymm11
vpaddq ymm4{k2}, ymm4, ymm9
vpaddq ymm4{k1}, ymm4, ymm14
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vmovdqu64 ymm14, YMMWORD PTR [rdi+2912]
vpermq ymm10, ymm5, 85
vpermq ymm11, YMMWORD PTR [rdi+3168], 0
vpsubq ymm8, ymm5, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2656]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3168], ymm13
vpsubq ymm5{k3}, ymm8, ymm11
vpaddq ymm5{k2}, ymm5, ymm9
vpaddq ymm5{k1}, ymm5, ymm14
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vmovdqu64 ymm14, YMMWORD PTR [rdi+2944]
vpermq ymm10, ymm6, 85
vpermq ymm11, YMMWORD PTR [rdi+3200], 0
vpsubq ymm8, ymm6, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2688]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3200], ymm13
vpsubq ymm6{k3}, ymm8, ymm11
vpaddq ymm6{k2}, ymm6, ymm9
vpaddq ymm6{k1}, ymm6, ymm14
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vmovdqu64 ymm14, YMMWORD PTR [rdi+2976]
vpermq ymm10, ymm7, 85
vpermq ymm11, YMMWORD PTR [rdi+3232], 0
vpsubq ymm8, ymm7, ymm14
vpermq ymm8, ymm8, 170
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13{k4}, ymm13, YMMWORD PTR [rdi+2720]
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3232], ymm13
vpsubq ymm7{k3}, ymm8, ymm11
vpaddq ymm7{k2}, ymm7, ymm9
vpaddq ymm7{k1}, ymm7, ymm14
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
call vg_p384_sqr4_ifma
vpermq ymm8, ymm0, 2
vpermq ymm9, ymm0, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3008]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm0{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm11
vpermq ymm8, ymm1, 2
vpermq ymm9, ymm1, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3040]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm1{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm11
vpermq ymm8, ymm2, 2
vpermq ymm9, ymm2, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3072]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm2{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm11
vpermq ymm8, ymm3, 2
vpermq ymm9, ymm3, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3104]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm3{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm11
vpermq ymm8, ymm4, 2
vpermq ymm9, ymm4, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3136]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm4{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm11
vpermq ymm8, ymm5, 2
vpermq ymm9, ymm5, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3168]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm5{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm11
vpermq ymm8, ymm6, 2
vpermq ymm9, ymm6, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3200]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm6{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm11
vpermq ymm8, ymm7, 2
vpermq ymm9, ymm7, 87
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, YMMWORD PTR [rdi+3232]
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm11{k1}, ymm10, ymm8
vmovdqa64 ymm7{k6}, ymm11
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm11
ret
.globl nd521
.p2align 5
nd521:
call vg_p521_sqr4_ifma
vpermq ymm11, ymm0, 85
vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
vpsubq ymm0{k4}, ymm0, ymm11
vpsubq ymm0{k5}, ymm0, YMMWORD PTR [rdi+3680]
vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
vpermq ymm11, ymm1, 85
vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
vpsubq ymm1{k4}, ymm1, ymm11
vpsubq ymm1{k5}, ymm1, YMMWORD PTR [rdi+3712]
vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
vpermq ymm11, ymm2, 85
vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
vpsubq ymm2{k4}, ymm2, ymm11
vpsubq ymm2{k5}, ymm2, YMMWORD PTR [rdi+3744]
vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
vpermq ymm11, ymm3, 85
vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
vpsubq ymm3{k4}, ymm3, ymm11
vpsubq ymm3{k5}, ymm3, YMMWORD PTR [rdi+3776]
vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
vpermq ymm11, ymm4, 85
vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
vpsubq ymm4{k4}, ymm4, ymm11
vpsubq ymm4{k5}, ymm4, YMMWORD PTR [rdi+3808]
vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
vpermq ymm11, ymm5, 85
vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
vpsubq ymm5{k4}, ymm5, ymm11
vpsubq ymm5{k5}, ymm5, YMMWORD PTR [rdi+3840]
vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
vpermq ymm11, ymm6, 85
vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
vpsubq ymm6{k4}, ymm6, ymm11
vpsubq ymm6{k5}, ymm6, YMMWORD PTR [rdi+3872]
vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
vpermq ymm11, ymm7, 85
vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
vpsubq ymm7{k4}, ymm7, ymm11
vpsubq ymm7{k5}, ymm7, YMMWORD PTR [rdi+3904]
vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
vpermq ymm11, ymm8, 85
vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
vpsubq ymm8{k4}, ymm8, ymm11
vpsubq ymm8{k5}, ymm8, YMMWORD PTR [rdi+3936]
vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
vpermq ymm11, ymm9, 85
vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
vpsubq ymm9{k4}, ymm9, ymm11
vpsubq ymm9{k5}, ymm9, YMMWORD PTR [rdi+3968]
vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
vpermq ymm11, ymm10, 85
vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
vpsubq ymm10{k4}, ymm10, ymm11
vpsubq ymm10{k5}, ymm10, YMMWORD PTR [rdi+4000]
vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
call vg_p521_sqr4_ifma
vmovdqu64 ymm17, YMMWORD PTR [rdi+4032]
vpermq ymm13, ymm0, 85
vpermq ymm14, YMMWORD PTR [rdi+4384], 0
vpsubq ymm11, ymm0, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3680]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4384], ymm16
vpsubq ymm0{k3}, ymm11, ymm14
vpaddq ymm0{k2}, ymm0, ymm12
vpaddq ymm0{k1}, ymm0, ymm17
vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
vmovdqu64 ymm17, YMMWORD PTR [rdi+4064]
vpermq ymm13, ymm1, 85
vpermq ymm14, YMMWORD PTR [rdi+4416], 0
vpsubq ymm11, ymm1, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3712]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4416], ymm16
vpsubq ymm1{k3}, ymm11, ymm14
vpaddq ymm1{k2}, ymm1, ymm12
vpaddq ymm1{k1}, ymm1, ymm17
vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
vmovdqu64 ymm17, YMMWORD PTR [rdi+4096]
vpermq ymm13, ymm2, 85
vpermq ymm14, YMMWORD PTR [rdi+4448], 0
vpsubq ymm11, ymm2, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3744]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4448], ymm16
vpsubq ymm2{k3}, ymm11, ymm14
vpaddq ymm2{k2}, ymm2, ymm12
vpaddq ymm2{k1}, ymm2, ymm17
vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
vmovdqu64 ymm17, YMMWORD PTR [rdi+4128]
vpermq ymm13, ymm3, 85
vpermq ymm14, YMMWORD PTR [rdi+4480], 0
vpsubq ymm11, ymm3, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3776]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4480], ymm16
vpsubq ymm3{k3}, ymm11, ymm14
vpaddq ymm3{k2}, ymm3, ymm12
vpaddq ymm3{k1}, ymm3, ymm17
vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
vmovdqu64 ymm17, YMMWORD PTR [rdi+4160]
vpermq ymm13, ymm4, 85
vpermq ymm14, YMMWORD PTR [rdi+4512], 0
vpsubq ymm11, ymm4, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3808]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4512], ymm16
vpsubq ymm4{k3}, ymm11, ymm14
vpaddq ymm4{k2}, ymm4, ymm12
vpaddq ymm4{k1}, ymm4, ymm17
vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
vmovdqu64 ymm17, YMMWORD PTR [rdi+4192]
vpermq ymm13, ymm5, 85
vpermq ymm14, YMMWORD PTR [rdi+4544], 0
vpsubq ymm11, ymm5, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3840]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4544], ymm16
vpsubq ymm5{k3}, ymm11, ymm14
vpaddq ymm5{k2}, ymm5, ymm12
vpaddq ymm5{k1}, ymm5, ymm17
vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
vmovdqu64 ymm17, YMMWORD PTR [rdi+4224]
vpermq ymm13, ymm6, 85
vpermq ymm14, YMMWORD PTR [rdi+4576], 0
vpsubq ymm11, ymm6, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3872]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4576], ymm16
vpsubq ymm6{k3}, ymm11, ymm14
vpaddq ymm6{k2}, ymm6, ymm12
vpaddq ymm6{k1}, ymm6, ymm17
vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
vmovdqu64 ymm17, YMMWORD PTR [rdi+4256]
vpermq ymm13, ymm7, 85
vpermq ymm14, YMMWORD PTR [rdi+4608], 0
vpsubq ymm11, ymm7, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3904]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4608], ymm16
vpsubq ymm7{k3}, ymm11, ymm14
vpaddq ymm7{k2}, ymm7, ymm12
vpaddq ymm7{k1}, ymm7, ymm17
vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
vmovdqu64 ymm17, YMMWORD PTR [rdi+4288]
vpermq ymm13, ymm8, 85
vpermq ymm14, YMMWORD PTR [rdi+4640], 0
vpsubq ymm11, ymm8, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3936]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4640], ymm16
vpsubq ymm8{k3}, ymm11, ymm14
vpaddq ymm8{k2}, ymm8, ymm12
vpaddq ymm8{k1}, ymm8, ymm17
vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
vmovdqu64 ymm17, YMMWORD PTR [rdi+4320]
vpermq ymm13, ymm9, 85
vpermq ymm14, YMMWORD PTR [rdi+4672], 0
vpsubq ymm11, ymm9, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+3968]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4672], ymm16
vpsubq ymm9{k3}, ymm11, ymm14
vpaddq ymm9{k2}, ymm9, ymm12
vpaddq ymm9{k1}, ymm9, ymm17
vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
vmovdqu64 ymm17, YMMWORD PTR [rdi+4352]
vpermq ymm13, ymm10, 85
vpermq ymm14, YMMWORD PTR [rdi+4704], 0
vpsubq ymm11, ymm10, ymm17
vpermq ymm11, ymm11, 170
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16{k4}, ymm16, YMMWORD PTR [rdi+4000]
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4704], ymm16
vpsubq ymm10{k3}, ymm11, ymm14
vpaddq ymm10{k2}, ymm10, ymm12
vpaddq ymm10{k1}, ymm10, ymm17
vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
call vg_p521_sqr4_ifma
vpermq ymm11, ymm0, 2
vpermq ymm12, ymm0, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4384]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm0{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
vmovdqa64 ymm0, ymm14
vpermq ymm11, ymm1, 2
vpermq ymm12, ymm1, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4416]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm1{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
vmovdqa64 ymm1, ymm14
vpermq ymm11, ymm2, 2
vpermq ymm12, ymm2, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4448]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm2{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
vmovdqa64 ymm2, ymm14
vpermq ymm11, ymm3, 2
vpermq ymm12, ymm3, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4480]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm3{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
vmovdqa64 ymm3, ymm14
vpermq ymm11, ymm4, 2
vpermq ymm12, ymm4, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4512]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm4{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
vmovdqa64 ymm4, ymm14
vpermq ymm11, ymm5, 2
vpermq ymm12, ymm5, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4544]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm5{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
vmovdqa64 ymm5, ymm14
vpermq ymm11, ymm6, 2
vpermq ymm12, ymm6, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4576]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm6{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
vmovdqa64 ymm6, ymm14
vpermq ymm11, ymm7, 2
vpermq ymm12, ymm7, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4608]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm7{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
vmovdqa64 ymm7, ymm14
vpermq ymm11, ymm8, 2
vpermq ymm12, ymm8, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4640]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm8{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
vmovdqa64 ymm8, ymm14
vpermq ymm11, ymm9, 2
vpermq ymm12, ymm9, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4672]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm9{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
vmovdqa64 ymm9, ymm14
vpermq ymm11, ymm10, 2
vpermq ymm12, ymm10, 87
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, YMMWORD PTR [rdi+4704]
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm14{k1}, ymm13, ymm11
vmovdqa64 ymm10{k6}, ymm14
vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
vmovdqa64 ymm10, ymm14
ret

.text
.globl md384
.p2align 5
md384:
call q384
vmovdqu64 ymm30, YMMWORD PTR [r10+144]
vmovdqu64 ymm31, YMMWORD PTR [r10+152]
vpermq ymm8, ymm0, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2496]
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpermq ymm8, ymm1, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2528]
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm1, ymm1, ymm8
vpsubq ymm1, ymm1, ymm9
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpermq ymm8, ymm2, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2560]
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm2, ymm2, ymm8
vpsubq ymm2, ymm2, ymm9
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpermq ymm8, ymm3, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2592]
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm3, ymm3, ymm8
vpsubq ymm3, ymm3, ymm9
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpermq ymm8, ymm4, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2624]
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm4, ymm4, ymm8
vpsubq ymm4, ymm4, ymm9
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpermq ymm8, ymm5, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2656]
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm5, ymm5, ymm8
vpsubq ymm5, ymm5, ymm9
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpermq ymm8, ymm6, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2688]
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm6, ymm6, ymm8
vpsubq ymm6, ymm6, ymm9
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpermq ymm8, ymm7, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2720]
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm7, ymm7, ymm8
vpsubq ymm7, ymm7, ymm9
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
call q384
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+144]
vmovdqu64 ymm31, YMMWORD PTR [r10+128]
vmovdqu64 ymm14, YMMWORD PTR [rdi+2752]
vpermq ymm10, ymm0, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3008]
vpsubq ymm8, ymm0, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2496]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3008], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm0, ymm30, 216
vmovdqa64 ymm0, ymm8
vmovdqu64 YMMWORD PTR [rdi+2496], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2784]
vpermq ymm10, ymm1, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3040]
vpsubq ymm8, ymm1, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2528]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3040], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm1, ymm30, 216
vmovdqa64 ymm1, ymm8
vmovdqu64 YMMWORD PTR [rdi+2528], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm2, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3072]
vpsubq ymm8, ymm2, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2560]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3072], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm2, ymm30, 216
vmovdqa64 ymm2, ymm8
vmovdqu64 YMMWORD PTR [rdi+2560], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2848]
vpermq ymm10, ymm3, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
vpsubq ymm8, ymm3, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2592]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3104], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm3, ymm30, 216
vmovdqa64 ymm3, ymm8
vmovdqu64 YMMWORD PTR [rdi+2592], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2880]
vpermq ymm10, ymm4, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3136]
vpsubq ymm8, ymm4, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2624]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3136], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm4, ymm30, 216
vmovdqa64 ymm4, ymm8
vmovdqu64 YMMWORD PTR [rdi+2624], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2912]
vpermq ymm10, ymm5, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3168]
vpsubq ymm8, ymm5, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2656]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3168], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm5, ymm30, 216
vmovdqa64 ymm5, ymm8
vmovdqu64 YMMWORD PTR [rdi+2656], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2944]
vpermq ymm10, ymm6, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3200]
vpsubq ymm8, ymm6, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2688]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3200], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm6, ymm30, 216
vmovdqa64 ymm6, ymm8
vmovdqu64 YMMWORD PTR [rdi+2688], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2976]
vpermq ymm10, ymm7, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3232]
vpsubq ymm8, ymm7, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2720]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3232], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm7, ymm30, 216
vmovdqa64 ymm7, ymm8
vmovdqu64 YMMWORD PTR [rdi+2720], ymm8
call q384
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+168]
vpermq ymm8, ymm0, 2
vpermq ymm9, ymm0, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3008]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm0, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm11
vpermq ymm8, ymm1, 2
vpermq ymm9, ymm1, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3040]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm1, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm11
vpermq ymm8, ymm2, 2
vpermq ymm9, ymm2, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm2, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm11
vpermq ymm8, ymm3, 2
vpermq ymm9, ymm3, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3104]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm3, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm11
vpermq ymm8, ymm4, 2
vpermq ymm9, ymm4, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3136]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm4, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm11
vpermq ymm8, ymm5, 2
vpermq ymm9, ymm5, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3168]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm5, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm11
vpermq ymm8, ymm6, 2
vpermq ymm9, ymm6, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3200]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm6, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm11
vpermq ymm8, ymm7, 2
vpermq ymm9, ymm7, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3232]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm7, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm11
ret
.p2align 5
q384:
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
.text
.globl md521
.p2align 5
md521:
call vg_p521_sqr4_ifma
vmovdqu64 ymm30, YMMWORD PTR [r10+144]
vmovdqu64 ymm31, YMMWORD PTR [r10+152]
vpermq ymm11, ymm0, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3680]
vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm0, ymm0, ymm11
vpsubq ymm0, ymm0, ymm12
vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
vpermq ymm11, ymm1, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3712]
vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm1, ymm1, ymm11
vpsubq ymm1, ymm1, ymm12
vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
vpermq ymm11, ymm2, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3744]
vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm2, ymm2, ymm11
vpsubq ymm2, ymm2, ymm12
vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
vpermq ymm11, ymm3, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3776]
vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm3, ymm3, ymm11
vpsubq ymm3, ymm3, ymm12
vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
vpermq ymm11, ymm4, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3808]
vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm4, ymm4, ymm11
vpsubq ymm4, ymm4, ymm12
vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
vpermq ymm11, ymm5, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3840]
vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm5, ymm5, ymm11
vpsubq ymm5, ymm5, ymm12
vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
vpermq ymm11, ymm6, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3872]
vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm6, ymm6, ymm11
vpsubq ymm6, ymm6, ymm12
vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
vpermq ymm11, ymm7, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3904]
vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm7, ymm7, ymm11
vpsubq ymm7, ymm7, ymm12
vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
vpermq ymm11, ymm8, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3936]
vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm8, ymm8, ymm11
vpsubq ymm8, ymm8, ymm12
vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
vpermq ymm11, ymm9, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+3968]
vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm9, ymm9, ymm11
vpsubq ymm9, ymm9, ymm12
vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
vpermq ymm11, ymm10, 85
vmovdqu64 ymm12, YMMWORD PTR [rdi+4000]
vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
vpandq ymm11, ymm11, ymm30
vpandq ymm12, ymm12, ymm31
vpsubq ymm10, ymm10, ymm11
vpsubq ymm10, ymm10, ymm12
vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
call vg_p521_sqr4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+144]
vmovdqu64 ymm31, YMMWORD PTR [r10+128]
vmovdqu64 ymm17, YMMWORD PTR [rdi+4032]
vpermq ymm13, ymm0, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4384]
vpsubq ymm11, ymm0, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3680]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4384], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm0, ymm30, 216
vmovdqa64 ymm0, ymm11
vmovdqu64 YMMWORD PTR [rdi+3680], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4064]
vpermq ymm13, ymm1, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4416]
vpsubq ymm11, ymm1, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4416], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm1, ymm30, 216
vmovdqa64 ymm1, ymm11
vmovdqu64 YMMWORD PTR [rdi+3712], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4096]
vpermq ymm13, ymm2, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4448]
vpsubq ymm11, ymm2, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3744]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4448], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm2, ymm30, 216
vmovdqa64 ymm2, ymm11
vmovdqu64 YMMWORD PTR [rdi+3744], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4128]
vpermq ymm13, ymm3, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
vpsubq ymm11, ymm3, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3776]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4480], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm3, ymm30, 216
vmovdqa64 ymm3, ymm11
vmovdqu64 YMMWORD PTR [rdi+3776], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4160]
vpermq ymm13, ymm4, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4512]
vpsubq ymm11, ymm4, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3808]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4512], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm4, ymm30, 216
vmovdqa64 ymm4, ymm11
vmovdqu64 YMMWORD PTR [rdi+3808], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4192]
vpermq ymm13, ymm5, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4544]
vpsubq ymm11, ymm5, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3840]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4544], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm5, ymm30, 216
vmovdqa64 ymm5, ymm11
vmovdqu64 YMMWORD PTR [rdi+3840], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4224]
vpermq ymm13, ymm6, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4576]
vpsubq ymm11, ymm6, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3872]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4576], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm6, ymm30, 216
vmovdqa64 ymm6, ymm11
vmovdqu64 YMMWORD PTR [rdi+3872], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4256]
vpermq ymm13, ymm7, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4608]
vpsubq ymm11, ymm7, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3904]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4608], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm7, ymm30, 216
vmovdqa64 ymm7, ymm11
vmovdqu64 YMMWORD PTR [rdi+3904], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4288]
vpermq ymm13, ymm8, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4640]
vpsubq ymm11, ymm8, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3936]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4640], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm8, ymm30, 216
vmovdqa64 ymm8, ymm11
vmovdqu64 YMMWORD PTR [rdi+3936], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4320]
vpermq ymm13, ymm9, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4672]
vpsubq ymm11, ymm9, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+3968]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4672], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm9, ymm30, 216
vmovdqa64 ymm9, ymm11
vmovdqu64 YMMWORD PTR [rdi+3968], ymm11
vmovdqu64 ymm17, YMMWORD PTR [rdi+4352]
vpermq ymm13, ymm10, 85
vmovdqu64 ymm14, YMMWORD PTR [rdi+4704]
vpsubq ymm11, ymm10, ymm17
vpermq ymm14, ymm14, 0
vpermq ymm11, ymm11, 170
vmovdqu64 ymm15, YMMWORD PTR [rdi+4000]
vpsllq ymm16, ymm13, 3
vpsubq ymm11, ymm11, ymm13
vpandq ymm15, ymm15, ymm30
vpaddq ymm16, ymm16, ymm14
vpaddq ymm12, ymm11, ymm11
vpsubq ymm16, ymm16, ymm15
vpaddq ymm11, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+4704], ymm16
vpandq ymm12, ymm12, ymm31
vpsubq ymm11, ymm11, ymm14
vpandq ymm17, ymm17, ymm29
vpaddq ymm11, ymm11, ymm12
vpaddq ymm11, ymm11, ymm17
vpternlogq ymm11, ymm10, ymm30, 216
vmovdqa64 ymm10, ymm11
vmovdqu64 YMMWORD PTR [rdi+4000], ymm11
call vg_p521_sqr4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+168]
vpermq ymm11, ymm0, 2
vpermq ymm12, ymm0, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4384]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm0, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
vmovdqa64 ymm0, ymm14
vpermq ymm11, ymm1, 2
vpermq ymm12, ymm1, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4416]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm1, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
vmovdqa64 ymm1, ymm14
vpermq ymm11, ymm2, 2
vpermq ymm12, ymm2, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm2, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
vmovdqa64 ymm2, ymm14
vpermq ymm11, ymm3, 2
vpermq ymm12, ymm3, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4480]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm3, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
vmovdqa64 ymm3, ymm14
vpermq ymm11, ymm4, 2
vpermq ymm12, ymm4, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4512]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm4, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
vmovdqa64 ymm4, ymm14
vpermq ymm11, ymm5, 2
vpermq ymm12, ymm5, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4544]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm5, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
vmovdqa64 ymm5, ymm14
vpermq ymm11, ymm6, 2
vpermq ymm12, ymm6, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4576]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm6, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
vmovdqa64 ymm6, ymm14
vpermq ymm11, ymm7, 2
vpermq ymm12, ymm7, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4608]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm7, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
vmovdqa64 ymm7, ymm14
vpermq ymm11, ymm8, 2
vpermq ymm12, ymm8, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4640]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm8, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
vmovdqa64 ymm8, ymm14
vpermq ymm11, ymm9, 2
vpermq ymm12, ymm9, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4672]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm9, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
vmovdqa64 ymm9, ymm14
vpermq ymm11, ymm10, 2
vpermq ymm12, ymm10, 87
vmovdqu64 ymm13, YMMWORD PTR [rdi+4704]
vpsubq ymm11, ymm11, ymm12
vpsubq ymm14, ymm11, ymm13
vpaddq ymm13, ymm11, ymm11
vpaddq ymm11, ymm13, ymm13
vpaddq ymm13, ymm13, ymm11
vpternlogq ymm14, ymm13, ymm29, 216
vpternlogq ymm10, ymm14, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
vmovdqa64 ymm10, ymm14
ret
.section .rodata
.p2align 5
sh48: .rept 2
.byte 128,128,128,128,0,1,128,128,128,128,128,128,8,9,128,128
.endr
sh48r: .rept 2
.byte 6,7,128,128,128,128,128,128,14,15,128,128,128,128,128,128
.endr
.section .note.GNU-stack,"",@progbits
