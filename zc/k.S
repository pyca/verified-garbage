.intel_syntax noprefix
.text
.p2align 6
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
.p2align 6
vg_p384_mul4_z:
	vmovdqu64 zmm31, ZMMWORD PTR [r10+0]
	vpaddq zmm31, zmm0, zmm31
	vmovdqu64 zmm30, ZMMWORD PTR [r10+64]
	vpaddq zmm30, zmm1, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [r10+128]
	vpaddq zmm29, zmm2, zmm29
	vmovdqu64 zmm28, ZMMWORD PTR [r10+64]
	vpaddq zmm28, zmm3, zmm28
	vmovdqu64 zmm27, ZMMWORD PTR [r10+64]
	vpaddq zmm27, zmm4, zmm27
	vmovdqu64 zmm26, ZMMWORD PTR [r10+64]
	vpaddq zmm26, zmm5, zmm26
	vmovdqu64 zmm25, ZMMWORD PTR [r10+64]
	vpaddq zmm25, zmm6, zmm25
	vmovdqu64 zmm24, ZMMWORD PTR [r10+64]
	vpaddq zmm24, zmm7, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vmovdqu64 zmm21, ZMMWORD PTR [r10+192]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vmovdqu64 zmm0, ZMMWORD PTR [r10+192]
	vpandq zmm0, zmm31, zmm0
	vmovdqu64 zmm24, ZMMWORD PTR [r10+192]
	vpandq zmm24, zmm30, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [r10+192]
	vpandq zmm23, zmm29, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [r10+192]
	vpandq zmm22, zmm28, zmm22
	vmovdqu64 zmm20, ZMMWORD PTR [r10+192]
	vpandq zmm20, zmm27, zmm20
	vmovdqu64 zmm19, ZMMWORD PTR [r10+192]
	vpandq zmm19, zmm26, zmm19
	vmovdqu64 zmm18, ZMMWORD PTR [r10+192]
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
	vmovdqu64 zmm31, ZMMWORD PTR [r10+0]
	vpaddq zmm31, zmm8, zmm31
	vmovdqu64 zmm30, ZMMWORD PTR [r10+64]
	vpaddq zmm30, zmm9, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [r10+128]
	vpaddq zmm29, zmm10, zmm29
	vmovdqu64 zmm28, ZMMWORD PTR [r10+64]
	vpaddq zmm28, zmm11, zmm28
	vmovdqu64 zmm27, ZMMWORD PTR [r10+64]
	vpaddq zmm27, zmm12, zmm27
	vmovdqu64 zmm26, ZMMWORD PTR [r10+64]
	vpaddq zmm26, zmm13, zmm26
	vmovdqu64 zmm25, ZMMWORD PTR [r10+64]
	vpaddq zmm25, zmm14, zmm25
	vmovdqu64 zmm24, ZMMWORD PTR [r10+64]
	vpaddq zmm24, zmm15, zmm24
	vpsrlq zmm23, zmm24, 48
	vpsllq zmm22, zmm23, 32
	vmovdqu64 zmm21, ZMMWORD PTR [r10+192]
	vpandq zmm21, zmm24, zmm21
	vpsubq zmm31, zmm31, zmm22
	vpaddq zmm31, zmm31, zmm23
	vpaddq zmm29, zmm29, zmm22
	vpaddq zmm29, zmm29, zmm23
	vmovdqu64 zmm8, ZMMWORD PTR [r10+192]
	vpandq zmm8, zmm31, zmm8
	vmovdqu64 zmm24, ZMMWORD PTR [r10+192]
	vpandq zmm24, zmm30, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [r10+192]
	vpandq zmm23, zmm29, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [r10+192]
	vpandq zmm22, zmm28, zmm22
	vmovdqu64 zmm20, ZMMWORD PTR [r10+192]
	vpandq zmm20, zmm27, zmm20
	vmovdqu64 zmm19, ZMMWORD PTR [r10+192]
	vpandq zmm19, zmm26, zmm19
	vmovdqu64 zmm18, ZMMWORD PTR [r10+192]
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
	vmovdqu64 ZMMWORD PTR [rdi+6528], zmm31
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
	vmovdqu64 zmm15, ZMMWORD PTR [r10+192]
	vpandq zmm15, zmm16, zmm15
	vpsllq zmm16, zmm31, 32
	vmovdqu64 zmm14, ZMMWORD PTR [r10+192]
	vpandq zmm14, zmm16, zmm14
	vpsrlq zmm16, zmm17, 16
	vpaddq zmm16, zmm14, zmm16
	vpsllq zmm14, zmm29, 32
	vmovdqu64 zmm13, ZMMWORD PTR [r10+192]
	vpandq zmm13, zmm14, zmm13
	vpsrlq zmm14, zmm31, 16
	vpaddq zmm14, zmm13, zmm14
	vpsllq zmm13, zmm27, 32
	vmovdqu64 zmm12, ZMMWORD PTR [r10+192]
	vpandq zmm12, zmm13, zmm12
	vpsrlq zmm13, zmm29, 16
	vpaddq zmm13, zmm12, zmm13
	vpsllq zmm12, zmm25, 32
	vmovdqu64 zmm11, ZMMWORD PTR [r10+192]
	vpandq zmm11, zmm12, zmm11
	vpsrlq zmm12, zmm27, 16
	vpaddq zmm12, zmm11, zmm12
	vpsllq zmm11, zmm23, 32
	vmovdqu64 zmm10, ZMMWORD PTR [r10+192]
	vpandq zmm10, zmm11, zmm10
	vpsrlq zmm11, zmm25, 16
	vpaddq zmm11, zmm10, zmm11
	vpsllq zmm10, zmm21, 32
	vmovdqu64 zmm9, ZMMWORD PTR [r10+192]
	vpandq zmm9, zmm10, zmm9
	vpsrlq zmm10, zmm23, 16
	vpaddq zmm10, zmm9, zmm10
	vpsllq zmm9, zmm19, 32
	vmovdqu64 zmm8, ZMMWORD PTR [r10+192]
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
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+6528]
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
	vmovdqu64 zmm25, ZMMWORD PTR [r10+192]
	vpandq zmm25, zmm26, zmm25
	vpsllq zmm26, zmm0, 32
	vmovdqu64 zmm24, ZMMWORD PTR [r10+192]
	vpandq zmm24, zmm26, zmm24
	vpsraq zmm26, zmm1, 16
	vpaddq zmm26, zmm24, zmm26
	vpsllq zmm24, zmm8, 32
	vmovdqu64 zmm23, ZMMWORD PTR [r10+192]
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
.globl p384_y
.p2align 6
p384_y:
push rbx
push rbp
push r12
push r13
push r14
push r15
xor ebx,ebx

21:
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 55
	je 22f
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3584]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 6144
	mul rcx
	lea rdx, [rip+TBL]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 3776
	mov ecx, 3
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+192]
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+384]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+576]
	vpternlogd zmm1, zmm2, zmm11, 216
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+768]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+960]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+1344]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1536]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2112]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2496]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2688]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3264]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+3648]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3840]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4224]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+4416]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4800]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4992]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+5376]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5568]
	vpternlogd zmm3, zmm4, zmm11, 216
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+5952]
	vpternlogd zmm4, zmm5, zmm11, 216
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 3776
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+32]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+128]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3680], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+96]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3648], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 3648
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+96]
	vpandq ymm28, ymm28, ymm27
	vpbroadcastq ymm0, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+48]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpandq ymm0, ymm0, ymm28
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpbroadcastq ymm1, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+54]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpandq ymm1, ymm1, ymm28
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpbroadcastq ymm2, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+60]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpandq ymm2, ymm2, ymm28
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpbroadcastq ymm3, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+66]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpandq ymm3, ymm3, ymm28
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpbroadcastq ymm4, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpandq ymm4, ymm4, ymm28
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpbroadcastq ymm5, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpandq ymm5, ymm5, ymm28
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpbroadcastq ymm6, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpandq ymm6, ymm6, ymm28
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpbroadcastq ymm7, QWORD PTR [rdx+40]
	vpbroadcastq ymm17, QWORD PTR [rdx+88]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm17, ymm17, 16
	vpternlogq ymm7, ymm17, ymm29, 216
	vpandq ymm7, ymm7, ymm28
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
22:
	vmovdqu64 ymm29, YMMWORD PTR [r10+152]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm16, ymm29, 216
	vpternlogq ymm8, ymm16, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm16, ymm29, 216
	vpternlogq ymm9, ymm16, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm16, ymm29, 216
	vpternlogq ymm10, ymm16, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm16, ymm29, 216
	vpternlogq ymm11, ymm16, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm16, ymm29, 216
	vpternlogq ymm12, ymm16, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm16, ymm29, 216
	vpternlogq ymm13, ymm16, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm16, ymm29, 216
	vpternlogq ymm14, ymm16, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm16, ymm29, 216
	vpternlogq ymm15, ymm16, ymm29, 216
	call vg_p384_mul4_ifma
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vpermq ymm8, ymm0, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm0, ymm31, 216
	vmovdqa64 ymm0, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vpermq ymm9, ymm1, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm1, ymm31, 216
	vmovdqa64 ymm1, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vpermq ymm10, ymm2, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm2, ymm31, 216
	vmovdqa64 ymm2, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vpermq ymm11, ymm3, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm3, ymm31, 216
	vmovdqa64 ymm3, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vpermq ymm12, ymm4, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm4, ymm31, 216
	vmovdqa64 ymm4, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vpermq ymm13, ymm5, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm5, ymm31, 216
	vmovdqa64 ymm5, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vpermq ymm14, ymm6, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm6, ymm31, 216
	vmovdqa64 ymm6, ymm16
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vpermq ymm15, ymm7, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 48
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpternlogq ymm16, ymm17, ymm30, 216
	vpternlogq ymm16, ymm7, ymm31, 216
	vmovdqa64 ymm7, ymm16
	call vg_p384_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm8, ymm0, 255
	vpaddq ymm16, ymm0, ymm0
	vpaddq ymm16, ymm16, ymm8
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm0, ymm16
	vpternlogq ymm8, ymm18, ymm30, 216
	vpternlogq ymm0, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm0, ymm16
	vpermq ymm9, ymm1, 255
	vpaddq ymm16, ymm1, ymm1
	vpaddq ymm16, ymm16, ymm9
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm1, ymm16
	vpternlogq ymm9, ymm18, ymm30, 216
	vpternlogq ymm1, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm1, ymm16
	vpermq ymm10, ymm2, 255
	vpaddq ymm16, ymm2, ymm2
	vpaddq ymm16, ymm16, ymm10
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm2, ymm16
	vpternlogq ymm10, ymm18, ymm30, 216
	vpternlogq ymm2, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm2, ymm16
	vpermq ymm11, ymm3, 255
	vpaddq ymm16, ymm3, ymm3
	vpaddq ymm16, ymm16, ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm3, ymm16
	vpternlogq ymm11, ymm18, ymm30, 216
	vpternlogq ymm3, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm3, ymm16
	vpermq ymm12, ymm4, 255
	vpaddq ymm16, ymm4, ymm4
	vpaddq ymm16, ymm16, ymm12
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm4, ymm16
	vpternlogq ymm12, ymm18, ymm30, 216
	vpternlogq ymm4, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm4, ymm16
	vpermq ymm13, ymm5, 255
	vpaddq ymm16, ymm5, ymm5
	vpaddq ymm16, ymm16, ymm13
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm5, ymm16
	vpternlogq ymm13, ymm18, ymm30, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm5, ymm16
	vpermq ymm14, ymm6, 255
	vpaddq ymm16, ymm6, ymm6
	vpaddq ymm16, ymm16, ymm14
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm6, ymm16
	vpternlogq ymm14, ymm18, ymm30, 216
	vpternlogq ymm6, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm6, ymm16
	vpermq ymm15, ymm7, 255
	vpaddq ymm16, ymm7, ymm7
	vpaddq ymm16, ymm16, ymm15
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
	vpsubq ymm16, ymm17, ymm16
	vpsubq ymm18, ymm7, ymm16
	vpternlogq ymm15, ymm18, ymm30, 216
	vpternlogq ymm7, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 149
	vpternlogq ymm16, ymm17, ymm29, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
	vpternlogq ymm16, ymm18, ymm30, 216
	vmovdqa64 ymm7, ymm16
	call vg_p384_mul4_ifma
	vmovdqu64 ymm27, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+208]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+240]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm0, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm0, 255
	vpsubq ymm18, ymm0, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2496]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm17
	vpternlogq ymm16, ymm0, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm1, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm1, 255
	vpsubq ymm18, ymm1, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2528]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
	vpternlogq ymm16, ymm1, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm2, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm2, 255
	vpsubq ymm18, ymm2, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm17
	vpternlogq ymm16, ymm2, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm3, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm3, 255
	vpsubq ymm18, ymm3, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2592]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm17
	vpternlogq ymm16, ymm3, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm4, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm4, 255
	vpsubq ymm18, ymm4, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2624]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm17
	vpternlogq ymm16, ymm4, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm5, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm5, 255
	vpsubq ymm18, ymm5, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2656]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm17
	vpternlogq ymm16, ymm5, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm6, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm6, 255
	vpsubq ymm18, ymm6, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2688]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm17
	vpternlogq ymm16, ymm6, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vmovdqa64 ymm17, ymm16
	vpternlogq ymm17, ymm7, ymm29, 216
	vpermq ymm17, ymm17, 161
	vpermq ymm18, ymm7, 255
	vpsubq ymm18, ymm7, ymm18
	vpternlogq ymm17, ymm18, ymm28, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2720]
	vpternlogq ymm17, ymm18, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm17
	vpternlogq ymm16, ymm7, ymm27, 216
	vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
	vpternlogq ymm16, ymm18, ymm30, 216
	vpermq ymm16, ymm16, 21
	vpsubq ymm16, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
	cmp rbx, 55
	jne 21b
vzeroupper
pop r15
pop r14
pop r13
pop r12
pop rbp
pop rbx
ret

.globl p384_z
.p2align 6
p384_z:
push rbx
push rbp
push r12
push r13
push r14
push r15
mov ebx,1

21:
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 55
	je 22f
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3584]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 6144
	mul rcx
	lea rdx, [rip+TBL]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 3776
	mov ecx, 3
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+192]
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+384]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+576]
	vpternlogd zmm1, zmm2, zmm11, 216
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+768]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+960]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+1344]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1536]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2112]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2496]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2688]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3264]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+3648]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3840]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4224]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+4416]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4800]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4992]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+5376]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5568]
	vpternlogd zmm3, zmm4, zmm11, 216
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+5952]
	vpternlogd zmm4, zmm5, zmm11, 216
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 3776
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+32]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+128]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3680], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+96]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3648], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 3648
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+96]
	vpandq ymm28, ymm28, ymm27
	vpbroadcastq ymm0, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+48]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpandq ymm0, ymm0, ymm28
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpbroadcastq ymm1, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+54]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpandq ymm1, ymm1, ymm28
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpbroadcastq ymm2, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+60]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpandq ymm2, ymm2, ymm28
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpbroadcastq ymm3, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+66]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpandq ymm3, ymm3, ymm28
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpbroadcastq ymm4, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpandq ymm4, ymm4, ymm28
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpbroadcastq ymm5, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpandq ymm5, ymm5, ymm28
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpbroadcastq ymm6, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpandq ymm6, ymm6, ymm28
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpbroadcastq ymm7, QWORD PTR [rdx+40]
	vpbroadcastq ymm17, QWORD PTR [rdx+88]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm17, ymm17, 16
	vpternlogq ymm7, ymm17, ymm29, 216
	vpandq ymm7, ymm7, ymm28
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 55
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+3584]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 6144
	mul rcx
	lea rdx, [rip+TBL]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 3776
	mov ecx, 3
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+192]
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+384]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+576]
	vpternlogd zmm1, zmm2, zmm11, 216
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+768]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+960]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+1344]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1536]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1920]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2112]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2496]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+2688]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3264]
	vpternlogd zmm1, zmm2, zmm11, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+3648]
	vpternlogd zmm2, zmm3, zmm11, 216
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3840]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4224]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+4416]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4800]
	vpternlogd zmm2, zmm3, zmm11, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4992]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm3, zmm4, zmm11, 216
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+5376]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5568]
	vpternlogd zmm3, zmm4, zmm11, 216
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm5, ZMMWORD PTR [rdx+5952]
	vpternlogd zmm4, zmm5, zmm11, 216
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 3776
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+32]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+128]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3680], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+96]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 ZMMWORD PTR [rdi+3648], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 3648
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+96]
	vpandq ymm28, ymm28, ymm27
	vpbroadcastq ymm0, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+48]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpandq ymm0, ymm0, ymm28
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpbroadcastq ymm1, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+54]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpandq ymm1, ymm1, ymm28
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpbroadcastq ymm2, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+60]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpandq ymm2, ymm2, ymm28
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpbroadcastq ymm3, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+66]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpandq ymm3, ymm3, ymm28
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpbroadcastq ymm4, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpandq ymm4, ymm4, ymm28
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpbroadcastq ymm5, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpandq ymm5, ymm5, ymm28
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpbroadcastq ymm6, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpandq ymm6, ymm6, ymm28
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpbroadcastq ymm7, QWORD PTR [rdx+40]
	vpbroadcastq ymm17, QWORD PTR [rdx+88]
	vpsrlq ymm7, ymm7, 16
	vpsrlq ymm17, ymm17, 16
	vpternlogq ymm7, ymm17, ymm29, 216
	vpandq ymm7, ymm7, ymm28
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
22:
	vmovdqu64 zmm29, ZMMWORD PTR [r10+256]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5504]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm0, zmm16, zmm29, 216
	vpternlogq zmm8, zmm16, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5568]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm1, zmm16, zmm29, 216
	vpternlogq zmm9, zmm16, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5632]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm2, zmm16, zmm29, 216
	vpternlogq zmm10, zmm16, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm3, zmm16, zmm29, 216
	vpternlogq zmm11, zmm16, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm4, zmm16, zmm29, 216
	vpternlogq zmm12, zmm16, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm5, zmm16, zmm29, 216
	vpternlogq zmm13, zmm16, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm6, zmm16, zmm29, 216
	vpternlogq zmm14, zmm16, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5440]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm7, zmm16, zmm29, 216
	vpternlogq zmm15, zmm16, zmm29, 216
	call vg_p384_mul4_z
	vmovdqu64 zmm31, ZMMWORD PTR [r10+256]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+256]
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm0
	vpermq zmm8, zmm0, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5504]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm1
	vpermq zmm9, zmm1, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5568]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm2
	vpermq zmm10, zmm2, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5632]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm3
	vpermq zmm11, zmm3, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5184]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5696]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm4
	vpermq zmm12, zmm4, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5248]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5760]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm5
	vpermq zmm13, zmm5, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5312]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5824]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm6
	vpermq zmm14, zmm6, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5376]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5888]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm7
	vpermq zmm15, zmm7, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5440]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5952]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm16
	call vg_p384_mul4_z
	vmovdqu64 zmm29, ZMMWORD PTR [r10+320]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+384]
	vpermq zmm8, zmm0, 255
	vpaddq zmm16, zmm0, zmm0
	vpaddq zmm16, zmm16, zmm8
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4480]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm0, zmm16
	vpternlogq zmm8, zmm18, zmm30, 216
	vpternlogq zmm0, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5504]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm0, zmm16
	vpermq zmm9, zmm1, 255
	vpaddq zmm16, zmm1, zmm1
	vpaddq zmm16, zmm16, zmm9
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4544]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm1, zmm16
	vpternlogq zmm9, zmm18, zmm30, 216
	vpternlogq zmm1, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm1
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5568]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm1, zmm16
	vpermq zmm10, zmm2, 255
	vpaddq zmm16, zmm2, zmm2
	vpaddq zmm16, zmm16, zmm10
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4608]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm2, zmm16
	vpternlogq zmm10, zmm18, zmm30, 216
	vpternlogq zmm2, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm2
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5632]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm2, zmm16
	vpermq zmm11, zmm3, 255
	vpaddq zmm16, zmm3, zmm3
	vpaddq zmm16, zmm16, zmm11
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4672]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm3, zmm16
	vpternlogq zmm11, zmm18, zmm30, 216
	vpternlogq zmm3, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm3
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5184]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5696]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm3, zmm16
	vpermq zmm12, zmm4, 255
	vpaddq zmm16, zmm4, zmm4
	vpaddq zmm16, zmm16, zmm12
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4736]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm4, zmm16
	vpternlogq zmm12, zmm18, zmm30, 216
	vpternlogq zmm4, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm4
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5248]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5760]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm4, zmm16
	vpermq zmm13, zmm5, 255
	vpaddq zmm16, zmm5, zmm5
	vpaddq zmm16, zmm16, zmm13
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4800]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm5, zmm16
	vpternlogq zmm13, zmm18, zmm30, 216
	vpternlogq zmm5, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm5
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5312]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5824]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm5, zmm16
	vpermq zmm14, zmm6, 255
	vpaddq zmm16, zmm6, zmm6
	vpaddq zmm16, zmm16, zmm14
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4864]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm6, zmm16
	vpternlogq zmm14, zmm18, zmm30, 216
	vpternlogq zmm6, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6400], zmm6
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5376]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5888]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm6, zmm16
	vpermq zmm15, zmm7, 255
	vpaddq zmm16, zmm7, zmm7
	vpaddq zmm16, zmm16, zmm15
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4928]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm7, zmm16
	vpternlogq zmm15, zmm18, zmm30, 216
	vpternlogq zmm7, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6464], zmm7
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5440]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5952]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm7, zmm16
	call vg_p384_mul4_z
	vmovdqu64 zmm27, ZMMWORD PTR [r10+320]
	vmovdqu64 zmm28, ZMMWORD PTR [r10+384]
	vmovdqu64 zmm29, ZMMWORD PTR [r10+256]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+448]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm0, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm0, 255
	vpsubq zmm18, zmm0, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm17
	vpternlogq zmm16, zmm0, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm1, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm1, 255
	vpsubq zmm18, zmm1, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm17
	vpternlogq zmm16, zmm1, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6144]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm2, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm2, 255
	vpsubq zmm18, zmm2, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm17
	vpternlogq zmm16, zmm2, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6208]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm3, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm3, 255
	vpsubq zmm18, zmm3, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm17
	vpternlogq zmm16, zmm3, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6272]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm4, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm4, 255
	vpsubq zmm18, zmm4, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm17
	vpternlogq zmm16, zmm4, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6336]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm5, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm5, 255
	vpsubq zmm18, zmm5, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm17
	vpternlogq zmm16, zmm5, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6400]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm6, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm6, 255
	vpsubq zmm18, zmm6, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm17
	vpternlogq zmm16, zmm6, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6464]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm7, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm7, 255
	vpsubq zmm18, zmm7, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5440]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm17
	vpternlogq zmm16, zmm7, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm16
	cmp rbx, 55
	jne 21b
vzeroupper
pop r15
pop r14
pop r13
pop r12
pop rbp
pop rbx
ret

.p2align 6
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
	.p2align 6
.p2align 6
vg_p521_mul4_z:
	vmovdqu64 zmm31, ZMMWORD PTR [r10+0]
	vpaddq zmm31, zmm0, zmm31
	vmovdqu64 zmm30, ZMMWORD PTR [r10+64]
	vpaddq zmm30, zmm1, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [r10+0]
	vpaddq zmm29, zmm2, zmm29
	vmovdqu64 zmm28, ZMMWORD PTR [r10+64]
	vpaddq zmm28, zmm3, zmm28
	vmovdqu64 zmm27, ZMMWORD PTR [r10+0]
	vpaddq zmm27, zmm4, zmm27
	vmovdqu64 zmm26, ZMMWORD PTR [r10+0]
	vpaddq zmm26, zmm5, zmm26
	vmovdqu64 zmm25, ZMMWORD PTR [r10+64]
	vpaddq zmm25, zmm6, zmm25
	vmovdqu64 zmm24, ZMMWORD PTR [r10+0]
	vpaddq zmm24, zmm7, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [r10+0]
	vpaddq zmm23, zmm8, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [r10+64]
	vpaddq zmm22, zmm9, zmm22
	vmovdqu64 zmm9, ZMMWORD PTR [r10+0]
	vpaddq zmm9, zmm10, zmm9
	vmovdqu64 zmm10, ZMMWORD PTR [r10+192]
	vpandq zmm10, zmm31, zmm10
	vmovdqu64 zmm8, ZMMWORD PTR [r10+128]
	vpandq zmm8, zmm30, zmm8
	vmovdqu64 zmm7, ZMMWORD PTR [r10+192]
	vpandq zmm7, zmm29, zmm7
	vmovdqu64 zmm6, ZMMWORD PTR [r10+128]
	vpandq zmm6, zmm28, zmm6
	vmovdqu64 zmm5, ZMMWORD PTR [r10+128]
	vpandq zmm5, zmm27, zmm5
	vmovdqu64 zmm4, ZMMWORD PTR [r10+192]
	vpandq zmm4, zmm26, zmm4
	vmovdqu64 zmm3, ZMMWORD PTR [r10+128]
	vpandq zmm3, zmm25, zmm3
	vmovdqu64 zmm2, ZMMWORD PTR [r10+128]
	vpandq zmm2, zmm24, zmm2
	vmovdqu64 zmm1, ZMMWORD PTR [r10+192]
	vpandq zmm1, zmm23, zmm1
	vmovdqu64 zmm0, ZMMWORD PTR [r10+128]
	vpandq zmm0, zmm22, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+9472], zmm21
	vmovdqu64 zmm21, ZMMWORD PTR [r10+128]
	vpandq zmm21, zmm9, zmm21
	vpsrlq zmm31, zmm31, 48
	vpsrlq zmm30, zmm30, 47
	vpsrlq zmm29, zmm29, 48
	vpsrlq zmm28, zmm28, 47
	vpsrlq zmm27, zmm27, 47
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 47
	vpsrlq zmm24, zmm24, 47
	vpsrlq zmm23, zmm23, 48
	vpsrlq zmm22, zmm22, 47
	vpsrlq zmm9, zmm9, 47
	vpaddq zmm10, zmm10, zmm9
	vpaddq zmm31, zmm8, zmm31
	vpaddq zmm30, zmm7, zmm30
	vpaddq zmm29, zmm6, zmm29
	vpaddq zmm28, zmm5, zmm28
	vpaddq zmm5, zmm4, zmm27
	vpaddq zmm6, zmm3, zmm26
	vpaddq zmm7, zmm2, zmm25
	vpaddq zmm8, zmm1, zmm24
	vpaddq zmm9, zmm0, zmm23
	vpaddq zmm27, zmm21, zmm22
	vmovdqu64 zmm26, ZMMWORD PTR [r10+0]
	vpaddq zmm26, zmm11, zmm26
	vmovdqu64 zmm25, ZMMWORD PTR [r10+64]
	vpaddq zmm25, zmm12, zmm25
	vmovdqu64 zmm24, ZMMWORD PTR [r10+0]
	vpaddq zmm24, zmm13, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [r10+64]
	vpaddq zmm23, zmm14, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [r10+0]
	vpaddq zmm22, zmm15, zmm22
	vmovdqu64 zmm21, ZMMWORD PTR [r10+0]
	vpaddq zmm21, zmm16, zmm21
	vmovdqu64 zmm16, ZMMWORD PTR [r10+64]
	vpaddq zmm16, zmm17, zmm16
	vmovdqu64 zmm17, ZMMWORD PTR [r10+0]
	vpaddq zmm17, zmm18, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [r10+0]
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [r10+64]
	vpaddq zmm19, zmm20, zmm19
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+9472]
	vmovdqu64 zmm15, ZMMWORD PTR [r10+0]
	vpaddq zmm15, zmm20, zmm15
	vmovdqu64 zmm20, ZMMWORD PTR [r10+192]
	vpandq zmm20, zmm26, zmm20
	vmovdqu64 zmm14, ZMMWORD PTR [r10+128]
	vpandq zmm14, zmm25, zmm14
	vmovdqu64 zmm13, ZMMWORD PTR [r10+192]
	vpandq zmm13, zmm24, zmm13
	vmovdqu64 zmm12, ZMMWORD PTR [r10+128]
	vpandq zmm12, zmm23, zmm12
	vmovdqu64 zmm11, ZMMWORD PTR [r10+128]
	vpandq zmm11, zmm22, zmm11
	vmovdqu64 zmm4, ZMMWORD PTR [r10+192]
	vpandq zmm4, zmm21, zmm4
	vmovdqu64 zmm3, ZMMWORD PTR [r10+128]
	vpandq zmm3, zmm16, zmm3
	vmovdqu64 zmm2, ZMMWORD PTR [r10+128]
	vpandq zmm2, zmm17, zmm2
	vmovdqu64 zmm1, ZMMWORD PTR [r10+192]
	vpandq zmm1, zmm18, zmm1
	vmovdqu64 zmm0, ZMMWORD PTR [r10+128]
	vpandq zmm0, zmm19, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+9536], zmm27
	vmovdqu64 zmm27, ZMMWORD PTR [r10+128]
	vpandq zmm27, zmm15, zmm27
	vpsrlq zmm26, zmm26, 48
	vpsrlq zmm25, zmm25, 47
	vpsrlq zmm24, zmm24, 48
	vpsrlq zmm23, zmm23, 47
	vpsrlq zmm22, zmm22, 47
	vpsrlq zmm21, zmm21, 48
	vpsrlq zmm16, zmm16, 47
	vpsrlq zmm17, zmm17, 47
	vpsrlq zmm18, zmm18, 48
	vpsrlq zmm19, zmm19, 47
	vpsrlq zmm15, zmm15, 47
	vpaddq zmm20, zmm20, zmm15
	vpaddq zmm26, zmm14, zmm26
	vpaddq zmm13, zmm13, zmm25
	vpaddq zmm14, zmm12, zmm24
	vpaddq zmm15, zmm11, zmm23
	vpaddq zmm25, zmm4, zmm22
	vpaddq zmm24, zmm3, zmm21
	vpaddq zmm23, zmm2, zmm16
	vpaddq zmm22, zmm1, zmm17
	vpaddq zmm21, zmm0, zmm18
	vpaddq zmm27, zmm27, zmm19
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+9536]
	vmovdqa64 zmm0, zmm10
	vmovdqa64 zmm1, zmm31
	vmovdqa64 zmm2, zmm30
	vmovdqa64 zmm3, zmm29
	vmovdqa64 zmm4, zmm28
	vmovdqa64 zmm10, zmm19
	vmovdqa64 zmm11, zmm20
	vmovdqa64 zmm12, zmm26
	vmovdqa64 zmm16, zmm25
	vmovdqa64 zmm17, zmm24
	vmovdqa64 zmm18, zmm23
	vmovdqa64 zmm19, zmm22
	vmovdqa64 zmm20, zmm21
	vmovdqa64 zmm21, zmm27
	vpaddq zmm31, zmm11, zmm11
	vpaddq zmm31, zmm12, zmm12
	vpaddq zmm30, zmm13, zmm13
	vpaddq zmm29, zmm14, zmm14
	vpaddq zmm28, zmm15, zmm15
	vpaddq zmm27, zmm16, zmm16
	vpaddq zmm26, zmm17, zmm17
	vpaddq zmm25, zmm18, zmm18
	vpaddq zmm24, zmm19, zmm19
	vpaddq zmm23, zmm20, zmm20
	vpaddq zmm22, zmm21, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+9472], zmm17
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm0, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+9536], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm11
	vpmadd52luq zmm17, zmm1, zmm22
	vpmadd52huq zmm20, zmm1, zmm22
	vpmadd52luq zmm17, zmm2, zmm23
	vpmadd52huq zmm20, zmm2, zmm23
	vpmadd52luq zmm17, zmm3, zmm24
	vpmadd52huq zmm20, zmm3, zmm24
	vpmadd52luq zmm17, zmm4, zmm25
	vpmadd52huq zmm20, zmm4, zmm25
	vpmadd52luq zmm17, zmm5, zmm26
	vpmadd52huq zmm20, zmm5, zmm26
	vpmadd52luq zmm17, zmm6, zmm27
	vpmadd52huq zmm20, zmm6, zmm27
	vpmadd52luq zmm17, zmm7, zmm28
	vpmadd52huq zmm20, zmm7, zmm28
	vpmadd52luq zmm17, zmm8, zmm29
	vpmadd52huq zmm20, zmm8, zmm29
	vpmadd52luq zmm17, zmm9, zmm30
	vpmadd52huq zmm20, zmm9, zmm30
	vpmadd52luq zmm17, zmm10, zmm31
	vpmadd52huq zmm20, zmm10, zmm31
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm12
	vmovdqu64 ZMMWORD PTR [rdi+9600], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm12
	vpmadd52luq zmm24, zmm1, zmm11
	vpmadd52huq zmm20, zmm1, zmm11
	vpmadd52luq zmm24, zmm2, zmm21
	vpmadd52huq zmm20, zmm2, zmm21
	vpmadd52luq zmm24, zmm3, zmm23
	vpmadd52huq zmm20, zmm3, zmm23
	vpmadd52luq zmm24, zmm4, zmm19
	vpmadd52huq zmm20, zmm4, zmm19
	vpmadd52luq zmm24, zmm5, zmm18
	vpmadd52huq zmm20, zmm5, zmm18
	vpmadd52luq zmm24, zmm6, zmm26
	vpmadd52huq zmm20, zmm6, zmm26
	vpmadd52luq zmm24, zmm7, zmm16
	vpmadd52huq zmm20, zmm7, zmm16
	vpmadd52luq zmm24, zmm8, zmm15
	vpmadd52huq zmm20, zmm8, zmm15
	vpmadd52luq zmm24, zmm9, zmm29
	vpmadd52huq zmm20, zmm9, zmm29
	vpmadd52luq zmm24, zmm10, zmm13
	vpmadd52huq zmm20, zmm10, zmm13
	vmovdqu64 ZMMWORD PTR [rdi+9664], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52luq zmm20, zmm0, zmm13
	vmovdqu64 ZMMWORD PTR [rdi+9728], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm13
	vpmadd52luq zmm20, zmm1, zmm31
	vpmadd52huq zmm24, zmm1, zmm31
	vpmadd52luq zmm20, zmm2, zmm11
	vpmadd52huq zmm24, zmm2, zmm11
	vpmadd52luq zmm20, zmm3, zmm22
	vpmadd52huq zmm24, zmm3, zmm22
	vpmadd52luq zmm20, zmm4, zmm23
	vpmadd52huq zmm24, zmm4, zmm23
	vpmadd52luq zmm20, zmm5, zmm19
	vpmadd52huq zmm24, zmm5, zmm19
	vpmadd52luq zmm20, zmm6, zmm25
	vpmadd52huq zmm24, zmm6, zmm25
	vpmadd52luq zmm20, zmm7, zmm26
	vpmadd52huq zmm24, zmm7, zmm26
	vpmadd52luq zmm20, zmm8, zmm16
	vpmadd52huq zmm24, zmm8, zmm16
	vpmadd52luq zmm20, zmm9, zmm28
	vpmadd52huq zmm24, zmm9, zmm28
	vpmadd52luq zmm20, zmm10, zmm29
	vpmadd52huq zmm24, zmm10, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+9792], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm14
	vmovdqu64 ZMMWORD PTR [rdi+9856], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm14
	vpmadd52luq zmm24, zmm1, zmm13
	vpmadd52huq zmm20, zmm1, zmm13
	vpmadd52luq zmm24, zmm2, zmm12
	vpmadd52huq zmm20, zmm2, zmm12
	vpmadd52luq zmm24, zmm3, zmm11
	vpmadd52huq zmm20, zmm3, zmm11
	vpmadd52luq zmm24, zmm4, zmm21
	vpmadd52huq zmm20, zmm4, zmm21
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+9536]
	vpmadd52luq zmm24, zmm5, zmm14
	vpmadd52huq zmm20, zmm5, zmm14
	vpmadd52luq zmm24, zmm6, zmm19
	vpmadd52huq zmm20, zmm6, zmm19
	vpmadd52luq zmm24, zmm7, zmm18
	vpmadd52huq zmm20, zmm7, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+9920], zmm17
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+9472]
	vpmadd52luq zmm24, zmm8, zmm17
	vpmadd52huq zmm20, zmm8, zmm17
	vpmadd52luq zmm24, zmm9, zmm16
	vpmadd52huq zmm20, zmm9, zmm16
	vpmadd52luq zmm24, zmm10, zmm15
	vpmadd52huq zmm20, zmm10, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+9984], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52luq zmm20, zmm0, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+10048], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm15
	vpmadd52luq zmm20, zmm1, zmm29
	vpmadd52huq zmm24, zmm1, zmm29
	vpmadd52luq zmm20, zmm2, zmm13
	vpmadd52huq zmm24, zmm2, zmm13
	vpmadd52luq zmm20, zmm3, zmm31
	vpmadd52huq zmm24, zmm3, zmm31
	vpmadd52luq zmm20, zmm4, zmm11
	vpmadd52huq zmm24, zmm4, zmm11
	vpmadd52luq zmm20, zmm5, zmm21
	vpmadd52huq zmm24, zmm5, zmm21
	vpmadd52luq zmm20, zmm6, zmm23
	vpmadd52huq zmm24, zmm6, zmm23
	vpmadd52luq zmm20, zmm7, zmm19
	vpmadd52huq zmm24, zmm7, zmm19
	vpmadd52luq zmm20, zmm8, zmm18
	vpmadd52huq zmm24, zmm8, zmm18
	vpmadd52luq zmm20, zmm9, zmm26
	vpmadd52huq zmm24, zmm9, zmm26
	vpmadd52luq zmm20, zmm10, zmm16
	vpmadd52huq zmm24, zmm10, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+10112], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+10176], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm0, zmm16
	vpmadd52luq zmm24, zmm1, zmm28
	vpmadd52huq zmm20, zmm1, zmm28
	vpmadd52luq zmm24, zmm2, zmm29
	vpmadd52huq zmm20, zmm2, zmm29
	vpmadd52luq zmm24, zmm3, zmm30
	vpmadd52huq zmm20, zmm3, zmm30
	vpmadd52luq zmm24, zmm4, zmm31
	vpmadd52huq zmm20, zmm4, zmm31
	vpmadd52luq zmm24, zmm5, zmm11
	vpmadd52huq zmm20, zmm5, zmm11
	vpmadd52luq zmm24, zmm6, zmm22
	vpmadd52huq zmm20, zmm6, zmm22
	vpmadd52luq zmm24, zmm7, zmm23
	vpmadd52huq zmm20, zmm7, zmm23
	vpmadd52luq zmm24, zmm8, zmm19
	vpmadd52huq zmm20, zmm8, zmm19
	vpmadd52luq zmm24, zmm9, zmm25
	vpmadd52huq zmm20, zmm9, zmm25
	vpmadd52luq zmm24, zmm10, zmm26
	vpmadd52huq zmm20, zmm10, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+10240], zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52luq zmm20, zmm0, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+10304], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm17
	vpmadd52luq zmm20, zmm1, zmm16
	vpmadd52huq zmm24, zmm1, zmm16
	vpmadd52luq zmm20, zmm2, zmm15
	vpmadd52huq zmm24, zmm2, zmm15
	vpmadd52luq zmm20, zmm3, zmm29
	vpmadd52huq zmm24, zmm3, zmm29
	vpmadd52luq zmm20, zmm4, zmm13
	vpmadd52huq zmm24, zmm4, zmm13
	vpmadd52luq zmm20, zmm5, zmm12
	vpmadd52huq zmm24, zmm5, zmm12
	vpmadd52luq zmm20, zmm6, zmm11
	vpmadd52huq zmm24, zmm6, zmm11
	vpmadd52luq zmm20, zmm7, zmm21
	vpmadd52huq zmm24, zmm7, zmm21
	vpmadd52luq zmm20, zmm8, zmm14
	vpmadd52huq zmm24, zmm8, zmm14
	vpmadd52luq zmm20, zmm9, zmm19
	vpmadd52huq zmm24, zmm9, zmm19
	vpmadd52luq zmm20, zmm10, zmm18
	vpmadd52huq zmm24, zmm10, zmm18
	vpxorq zmm17, zmm17, zmm17
	vpmadd52luq zmm17, zmm0, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+10368], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm0, zmm18
	vpmadd52luq zmm17, zmm1, zmm26
	vpmadd52huq zmm24, zmm1, zmm26
	vpmadd52luq zmm17, zmm2, zmm16
	vpmadd52huq zmm24, zmm2, zmm16
	vpmadd52luq zmm17, zmm3, zmm28
	vpmadd52huq zmm24, zmm3, zmm28
	vpmadd52luq zmm17, zmm4, zmm29
	vpmadd52huq zmm24, zmm4, zmm29
	vpmadd52luq zmm17, zmm5, zmm13
	vpmadd52huq zmm24, zmm5, zmm13
	vpmadd52luq zmm17, zmm6, zmm31
	vpmadd52huq zmm24, zmm6, zmm31
	vpmadd52luq zmm17, zmm7, zmm11
	vpmadd52huq zmm24, zmm7, zmm11
	vpmadd52luq zmm17, zmm8, zmm21
	vpmadd52huq zmm24, zmm8, zmm21
	vpmadd52luq zmm17, zmm9, zmm23
	vpmadd52huq zmm24, zmm9, zmm23
	vpmadd52luq zmm17, zmm10, zmm19
	vpmadd52huq zmm24, zmm10, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+10432], zmm24
	vpxorq zmm24, zmm24, zmm24
	vpmadd52luq zmm24, zmm0, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+10496], zmm17
	vpxorq zmm17, zmm17, zmm17
	vpmadd52huq zmm17, zmm0, zmm19
	vpmadd52luq zmm24, zmm1, zmm25
	vpmadd52huq zmm17, zmm1, zmm25
	vpmadd52luq zmm24, zmm2, zmm26
	vpmadd52huq zmm17, zmm2, zmm26
	vpmadd52luq zmm24, zmm3, zmm27
	vpmadd52huq zmm17, zmm3, zmm27
	vpmadd52luq zmm24, zmm4, zmm28
	vpmadd52huq zmm17, zmm4, zmm28
	vpmadd52luq zmm24, zmm5, zmm29
	vpmadd52huq zmm17, zmm5, zmm29
	vpmadd52luq zmm24, zmm6, zmm30
	vpmadd52huq zmm17, zmm6, zmm30
	vpmadd52luq zmm24, zmm7, zmm31
	vpmadd52huq zmm17, zmm7, zmm31
	vpmadd52luq zmm24, zmm8, zmm11
	vpmadd52huq zmm17, zmm8, zmm11
	vpmadd52luq zmm24, zmm9, zmm22
	vpmadd52huq zmm17, zmm9, zmm22
	vpmadd52luq zmm24, zmm10, zmm23
	vpmadd52huq zmm17, zmm10, zmm23
	vpxorq zmm30, zmm30, zmm30
	vpmadd52luq zmm30, zmm0, zmm14
	vpxorq zmm27, zmm27, zmm27
	vpmadd52huq zmm27, zmm0, zmm14
	vpmadd52luq zmm30, zmm1, zmm19
	vpmadd52huq zmm27, zmm1, zmm19
	vpmadd52luq zmm30, zmm2, zmm18
	vpmadd52huq zmm27, zmm2, zmm18
	vpmadd52luq zmm30, zmm3, zmm26
	vpmadd52huq zmm27, zmm3, zmm26
	vpmadd52luq zmm30, zmm4, zmm16
	vpmadd52huq zmm27, zmm4, zmm16
	vpmadd52luq zmm30, zmm5, zmm15
	vpmadd52huq zmm27, zmm5, zmm15
	vpmadd52luq zmm30, zmm6, zmm29
	vpmadd52huq zmm27, zmm6, zmm29
	vpmadd52luq zmm30, zmm7, zmm13
	vpmadd52huq zmm27, zmm7, zmm13
	vpmadd52luq zmm30, zmm8, zmm12
	vpmadd52huq zmm27, zmm8, zmm12
	vpmadd52luq zmm30, zmm9, zmm11
	vpmadd52huq zmm27, zmm9, zmm11
	vpmadd52luq zmm30, zmm10, zmm21
	vpmadd52huq zmm27, zmm10, zmm21
	vpxorq zmm22, zmm22, zmm22
	vpmadd52luq zmm22, zmm0, zmm21
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm0, zmm21
	vpmadd52luq zmm22, zmm1, zmm23
	vpmadd52huq zmm18, zmm1, zmm23
	vpmadd52luq zmm22, zmm2, zmm19
	vpmadd52huq zmm18, zmm2, zmm19
	vpmadd52luq zmm22, zmm3, zmm25
	vpmadd52huq zmm18, zmm3, zmm25
	vpmadd52luq zmm22, zmm4, zmm26
	vpmadd52huq zmm18, zmm4, zmm26
	vpmadd52luq zmm22, zmm5, zmm16
	vpmadd52huq zmm18, zmm5, zmm16
	vpmadd52luq zmm22, zmm6, zmm28
	vpmadd52huq zmm18, zmm6, zmm28
	vpmadd52luq zmm22, zmm7, zmm29
	vpmadd52huq zmm18, zmm7, zmm29
	vpmadd52luq zmm22, zmm8, zmm13
	vpmadd52huq zmm18, zmm8, zmm13
	vpmadd52luq zmm22, zmm9, zmm31
	vpmadd52huq zmm18, zmm9, zmm31
	vpmadd52luq zmm22, zmm10, zmm11
	vpmadd52huq zmm18, zmm10, zmm11
	vpsllq zmm31, zmm18, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+9920]
	vpaddq zmm0, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+9600]
	vpsllq zmm31, zmm31, 4
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+9728]
	vpaddq zmm1, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+9664]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+9856]
	vpaddq zmm2, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+9792]
	vpsllq zmm31, zmm31, 4
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+10048]
	vpaddq zmm3, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+9984]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+10176]
	vpaddq zmm4, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+10112]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+10304]
	vpaddq zmm5, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+10240]
	vpsllq zmm31, zmm31, 4
	vpaddq zmm6, zmm20, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+10368]
	vpsllq zmm31, zmm31, 5
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+10496]
	vpaddq zmm7, zmm29, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+10432]
	vpsllq zmm31, zmm31, 5
	vpaddq zmm8, zmm24, zmm31
	vpsllq zmm31, zmm17, 4
	vpaddq zmm9, zmm30, zmm31
	vpsllq zmm31, zmm27, 5
	vpaddq zmm10, zmm22, zmm31
	ret
	.p2align 6
.globl p521_y
.p2align 6
p521_y:
push rbx
push rbp
push r12
push r13
push r14
push r15
xor ebx,ebx

21:
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 75
	je 22f
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+5824]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 9216
	mul rcx
	lea rdx, [rip+TBL]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 5952
	mov ecx, 9
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+6336]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+6912]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+7488]
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+8064]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+8640]
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 5952
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5696], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5712], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 5632
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm26, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
22:
	vmovdqu64 ymm29, YMMWORD PTR [r10+152]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm22, ymm29, 216
	vpternlogq ymm11, ymm22, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm22, ymm29, 216
	vpternlogq ymm12, ymm22, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm22, ymm29, 216
	vpternlogq ymm13, ymm22, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm22, ymm29, 216
	vpternlogq ymm14, ymm22, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm22, ymm29, 216
	vpternlogq ymm15, ymm22, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm22, ymm29, 216
	vpternlogq ymm16, ymm22, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm22, ymm29, 216
	vpternlogq ymm17, ymm22, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm22, ymm29, 216
	vpternlogq ymm18, ymm22, ymm29, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm22, ymm29, 216
	vpternlogq ymm19, ymm22, ymm29, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm22, ymm29, 216
	vpternlogq ymm20, ymm22, ymm29, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm22, ymm29, 216
	vpternlogq ymm21, ymm22, ymm29, 216
	call vg_p521_mul4_ifma
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vpermq ymm11, ymm0, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm0, ymm31, 216
	vmovdqa64 ymm0, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vpermq ymm12, ymm1, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm1, ymm31, 216
	vmovdqa64 ymm1, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vpermq ymm13, ymm2, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm2, ymm31, 216
	vmovdqa64 ymm2, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vpermq ymm14, ymm3, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm3, ymm31, 216
	vmovdqa64 ymm3, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vpermq ymm15, ymm4, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm4, ymm31, 216
	vmovdqa64 ymm4, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vpermq ymm16, ymm5, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm5, ymm31, 216
	vmovdqa64 ymm5, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vpermq ymm17, ymm6, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm6, ymm31, 216
	vmovdqa64 ymm6, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vpermq ymm18, ymm7, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm7, ymm31, 216
	vmovdqa64 ymm7, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vpermq ymm19, ymm8, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm8, ymm31, 216
	vmovdqa64 ymm8, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vpermq ymm20, ymm9, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm9, ymm31, 216
	vmovdqa64 ymm9, ymm22
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	vpermq ymm21, ymm10, 255
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 48
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpternlogq ymm22, ymm23, ymm30, 216
	vpternlogq ymm22, ymm10, ymm31, 216
	vmovdqa64 ymm10, ymm22
	call vg_p521_mul4_ifma
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm11, ymm0, 255
	vpaddq ymm22, ymm0, ymm0
	vpaddq ymm22, ymm22, ymm11
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3328]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm0, ymm22
	vpternlogq ymm11, ymm24, ymm30, 216
	vpternlogq ymm0, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm0, ymm22
	vpermq ymm12, ymm1, 255
	vpaddq ymm22, ymm1, ymm1
	vpaddq ymm22, ymm22, ymm12
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3360]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm1, ymm22
	vpternlogq ymm12, ymm24, ymm30, 216
	vpternlogq ymm1, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm1, ymm22
	vpermq ymm13, ymm2, 255
	vpaddq ymm22, ymm2, ymm2
	vpaddq ymm22, ymm22, ymm13
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3392]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm2, ymm22
	vpternlogq ymm13, ymm24, ymm30, 216
	vpternlogq ymm2, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm2, ymm22
	vpermq ymm14, ymm3, 255
	vpaddq ymm22, ymm3, ymm3
	vpaddq ymm22, ymm22, ymm14
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3424]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm3, ymm22
	vpternlogq ymm14, ymm24, ymm30, 216
	vpternlogq ymm3, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm3, ymm22
	vpermq ymm15, ymm4, 255
	vpaddq ymm22, ymm4, ymm4
	vpaddq ymm22, ymm22, ymm15
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3456]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm4, ymm22
	vpternlogq ymm15, ymm24, ymm30, 216
	vpternlogq ymm4, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm4, ymm22
	vpermq ymm16, ymm5, 255
	vpaddq ymm22, ymm5, ymm5
	vpaddq ymm22, ymm22, ymm16
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3488]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm5, ymm22
	vpternlogq ymm16, ymm24, ymm30, 216
	vpternlogq ymm5, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm5, ymm22
	vpermq ymm17, ymm6, 255
	vpaddq ymm22, ymm6, ymm6
	vpaddq ymm22, ymm22, ymm17
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3520]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm6, ymm22
	vpternlogq ymm17, ymm24, ymm30, 216
	vpternlogq ymm6, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm6, ymm22
	vpermq ymm18, ymm7, 255
	vpaddq ymm22, ymm7, ymm7
	vpaddq ymm22, ymm22, ymm18
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3552]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm7, ymm22
	vpternlogq ymm18, ymm24, ymm30, 216
	vpternlogq ymm7, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm7, ymm22
	vpermq ymm19, ymm8, 255
	vpaddq ymm22, ymm8, ymm8
	vpaddq ymm22, ymm22, ymm19
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3584]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm8, ymm22
	vpternlogq ymm19, ymm24, ymm30, 216
	vpternlogq ymm8, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm8, ymm22
	vpermq ymm20, ymm9, 255
	vpaddq ymm22, ymm9, ymm9
	vpaddq ymm22, ymm22, ymm20
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3616]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm9, ymm22
	vpternlogq ymm20, ymm24, ymm30, 216
	vpternlogq ymm9, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm9, ymm22
	vpermq ymm21, ymm10, 255
	vpaddq ymm22, ymm10, ymm10
	vpaddq ymm22, ymm22, ymm21
	vmovdqu64 ymm23, YMMWORD PTR [rdi+3648]
	vpsubq ymm22, ymm23, ymm22
	vpsubq ymm24, ymm10, ymm22
	vpternlogq ymm21, ymm24, ymm30, 216
	vpternlogq ymm10, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 149
	vpternlogq ymm22, ymm23, ymm29, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vpternlogq ymm22, ymm24, ymm30, 216
	vmovdqa64 ymm10, ymm22
	call vg_p521_mul4_ifma
	vmovdqu64 ymm27, YMMWORD PTR [r10+184]
	vmovdqu64 ymm28, YMMWORD PTR [r10+208]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+240]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm0, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm0, 255
	vpsubq ymm24, ymm0, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3680]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm23
	vpternlogq ymm22, ymm0, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3328]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm1, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm1, 255
	vpsubq ymm24, ymm1, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3712]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm23
	vpternlogq ymm22, ymm1, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3360]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm2, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm2, 255
	vpsubq ymm24, ymm2, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3744]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm23
	vpternlogq ymm22, ymm2, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3392]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm3, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm3, 255
	vpsubq ymm24, ymm3, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3776]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm23
	vpternlogq ymm22, ymm3, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3424]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm4, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm4, 255
	vpsubq ymm24, ymm4, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3808]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm23
	vpternlogq ymm22, ymm4, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3456]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm5, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm5, 255
	vpsubq ymm24, ymm5, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3840]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm23
	vpternlogq ymm22, ymm5, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3488]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm6, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm6, 255
	vpsubq ymm24, ymm6, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3872]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm23
	vpternlogq ymm22, ymm6, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3520]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm7, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm7, 255
	vpsubq ymm24, ymm7, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3904]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm23
	vpternlogq ymm22, ymm7, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3552]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm8, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm8, 255
	vpsubq ymm24, ymm8, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3936]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm23
	vpternlogq ymm22, ymm8, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3584]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm9, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm9, 255
	vpsubq ymm24, ymm9, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3968]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm23
	vpternlogq ymm22, ymm9, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3616]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqa64 ymm23, ymm22
	vpternlogq ymm23, ymm10, ymm29, 216
	vpermq ymm23, ymm23, 161
	vpermq ymm24, ymm10, 255
	vpsubq ymm24, ymm10, ymm24
	vpternlogq ymm23, ymm24, ymm28, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4000]
	vpternlogq ymm23, ymm24, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm23
	vpternlogq ymm22, ymm10, ymm27, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3648]
	vpternlogq ymm22, ymm24, ymm30, 216
	vpermq ymm22, ymm22, 21
	vpsubq ymm22, ymm22, ymm23
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	cmp rbx, 75
	jne 21b
vzeroupper
pop r15
pop r14
pop r13
pop r12
pop rbp
pop rbx
ret

.globl p521_z
.p2align 6
p521_z:
push rbx
push rbp
push r12
push r13
push r14
push r15
mov ebx,1

21:
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 75
	je 22f
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+5824]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 9216
	mul rcx
	lea rdx, [rip+TBL]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 5952
	mov ecx, 9
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+6336]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+6912]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+7488]
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+8064]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+8640]
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 5952
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5696], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5712], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 5632
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm26, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
	mov QWORD PTR [r10+240], r12
	mov QWORD PTR [r10+248], r12
	mov QWORD PTR [r10+256], r12
	mov QWORD PTR [r10+264], r12
	add rbx, 1
	cmp rbx, 75
	mov rcx, rbx
	shl rcx, 3
	sub rcx, rbx
	add rcx, 63
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+5824]
	and rcx, 7
	shr rax, cl
	and rax, 255
	mov rdx, rax
	shr rdx, 7
	xor r9d, r9d
	sub r9, rdx
	xor rax, r9
	and rax, 255
	add rax, 1
	shr rax, 1
	mov r8, rax
	sub r8, 1
	sbb r12, r12
	mov rax, rbx
	mov ecx, 9216
	mul rcx
	lea rdx, [rip+TBL]
	add rdx, rax
	mov rax, r8
	shl rax, 63
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm10, rcx
	vpbroadcastq zmm10, xmm10
	mov rax, r8
	shl rax, 62
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm11, rcx
	vpbroadcastq zmm11, xmm11
	mov rax, r8
	shl rax, 61
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm12, rcx
	vpbroadcastq zmm12, xmm12
	mov rax, r8
	shl rax, 60
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm13, rcx
	vpbroadcastq zmm13, xmm13
	mov rax, r8
	shl rax, 59
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm14, rcx
	vpbroadcastq zmm14, xmm14
	mov rax, r8
	shl rax, 58
	shr rax, 63
	xor ecx, ecx
	sub rcx, rax
	vmovq xmm15, rcx
	vpbroadcastq zmm15, xmm15
	mov r11, rdi
	add r11, 5952
	mov ecx, 9
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
	vpternlogd zmm0, zmm1, zmm12, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1152]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
	vpternlogd zmm1, zmm2, zmm12, 216
	vpternlogd zmm0, zmm1, zmm13, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+2304]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+2880]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+3456]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+4032]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vpternlogd zmm0, zmm1, zmm14, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+4608]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5184]
	vpternlogd zmm1, zmm2, zmm12, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+5760]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+6336]
	vpternlogd zmm2, zmm3, zmm12, 216
	vpternlogd zmm1, zmm2, zmm13, 216
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+6912]
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+7488]
	vpternlogd zmm2, zmm3, zmm12, 216
	vmovdqu32 zmm3, ZMMWORD PTR [rdx+8064]
	vmovdqu32 zmm4, ZMMWORD PTR [rdx+8640]
	vpternlogd zmm3, zmm4, zmm12, 216
	vpternlogd zmm2, zmm3, zmm13, 216
	vpternlogd zmm1, zmm2, zmm14, 216
	vpternlogd zmm0, zmm1, zmm15, 216
	vmovdqu32 ZMMWORD PTR [r11], zmm0
	add rdx, 64
	add r11, 64
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	add rdx, 5952
	vmovdqu32 zmm0, ZMMWORD PTR [rdx]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5696], zmm0
	vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
	vpternlogd zmm0, zmm1, zmm10, 216
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
	vpternlogd zmm1, zmm2, zmm10, 216
	vpternlogd zmm0, zmm1, zmm11, 216
	vmovdqu32 ZMMWORD PTR [rdi+5712], zmm0
	vzeroupper
	mov rdx, rdi
	add rdx, 5632
	vmovdqu64 ymm29, YMMWORD PTR [r10+184]
	vmovdqu64 ymm26, YMMWORD PTR [r10+128]
	vmovdqu64 ymm27, YMMWORD PTR [r10+64]
	vmovdqu64 ymm28, YMMWORD PTR [r10+96]
	vpandq ymm27, ymm27, ymm26
	vpandq ymm28, ymm28, ymm26
	vpbroadcastq ymm0, QWORD PTR [rdx+6]
	vpbroadcastq ymm17, QWORD PTR [rdx+78]
	vpternlogq ymm0, ymm17, ymm29, 216
	vpsrlq ymm0, ymm0, 7
	vpandq ymm0, ymm0, ymm28
	vpbroadcastq ymm1, QWORD PTR [rdx+12]
	vpbroadcastq ymm17, QWORD PTR [rdx+84]
	vpternlogq ymm1, ymm17, ymm29, 216
	vpsrlq ymm1, ymm1, 7
	vpandq ymm1, ymm1, ymm27
	vpbroadcastq ymm2, QWORD PTR [rdx+18]
	vpbroadcastq ymm17, QWORD PTR [rdx+90]
	vpternlogq ymm2, ymm17, ymm29, 216
	vpsrlq ymm2, ymm2, 6
	vpandq ymm2, ymm2, ymm28
	vpbroadcastq ymm3, QWORD PTR [rdx+24]
	vpbroadcastq ymm17, QWORD PTR [rdx+96]
	vpternlogq ymm3, ymm17, ymm29, 216
	vpsrlq ymm3, ymm3, 6
	vpandq ymm3, ymm3, ymm27
	vpbroadcastq ymm4, QWORD PTR [rdx+30]
	vpbroadcastq ymm17, QWORD PTR [rdx+102]
	vpternlogq ymm4, ymm17, ymm29, 216
	vpsrlq ymm4, ymm4, 5
	vpandq ymm4, ymm4, ymm27
	vpbroadcastq ymm5, QWORD PTR [rdx+36]
	vpbroadcastq ymm17, QWORD PTR [rdx+108]
	vpternlogq ymm5, ymm17, ymm29, 216
	vpsrlq ymm5, ymm5, 4
	vpandq ymm5, ymm5, ymm28
	vpbroadcastq ymm6, QWORD PTR [rdx+42]
	vpbroadcastq ymm17, QWORD PTR [rdx+114]
	vpternlogq ymm6, ymm17, ymm29, 216
	vpsrlq ymm6, ymm6, 4
	vpandq ymm6, ymm6, ymm27
	vpbroadcastq ymm7, QWORD PTR [rdx+48]
	vpbroadcastq ymm17, QWORD PTR [rdx+120]
	vpternlogq ymm7, ymm17, ymm29, 216
	vpsrlq ymm7, ymm7, 3
	vpandq ymm7, ymm7, ymm27
	vpbroadcastq ymm8, QWORD PTR [rdx+54]
	vpbroadcastq ymm17, QWORD PTR [rdx+126]
	vpternlogq ymm8, ymm17, ymm29, 216
	vpsrlq ymm8, ymm8, 2
	vpandq ymm8, ymm8, ymm28
	vpbroadcastq ymm9, QWORD PTR [rdx+60]
	vpbroadcastq ymm17, QWORD PTR [rdx+132]
	vpternlogq ymm9, ymm17, ymm29, 216
	vpsrlq ymm9, ymm9, 2
	vpbroadcastq ymm18, QWORD PTR [rdx]
	vpbroadcastq ymm17, QWORD PTR [rdx+72]
	vpternlogq ymm18, ymm17, ymm29, 216
	vpsllq ymm18, ymm18, 39
	vpaddq ymm9, ymm9, ymm18
	vpandq ymm9, ymm9, ymm27
	vpbroadcastq ymm10, QWORD PTR [rdx+1]
	vpbroadcastq ymm17, QWORD PTR [rdx+73]
	vpternlogq ymm10, ymm17, ymm29, 216
	vpsrlq ymm10, ymm10, 0
	vpandq ymm10, ymm10, ymm27
	vmovq xmm30, r9
	vpermq ymm30, ymm30, 81
	vpxorq ymm0, ymm0, ymm30
	vpsubq ymm0, ymm0, ymm30
	vpxorq ymm1, ymm1, ymm30
	vpsubq ymm1, ymm1, ymm30
	vpxorq ymm2, ymm2, ymm30
	vpsubq ymm2, ymm2, ymm30
	vpxorq ymm3, ymm3, ymm30
	vpsubq ymm3, ymm3, ymm30
	vpxorq ymm4, ymm4, ymm30
	vpsubq ymm4, ymm4, ymm30
	vpxorq ymm5, ymm5, ymm30
	vpsubq ymm5, ymm5, ymm30
	vpxorq ymm6, ymm6, ymm30
	vpsubq ymm6, ymm6, ymm30
	vpxorq ymm7, ymm7, ymm30
	vpsubq ymm7, ymm7, ymm30
	vpxorq ymm8, ymm8, ymm30
	vpsubq ymm8, ymm8, ymm30
	vpxorq ymm9, ymm9, ymm30
	vpsubq ymm9, ymm9, ymm30
	vpxorq ymm10, ymm10, ymm30
	vpsubq ymm10, ymm10, ymm30
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm7
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm8
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm9
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm10
22:
	vmovdqu64 zmm29, ZMMWORD PTR [r10+256]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+7360]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8064]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+6656]
	vpternlogq zmm0, zmm22, zmm29, 216
	vpternlogq zmm11, zmm22, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+7424]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8128]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+6720]
	vpternlogq zmm1, zmm22, zmm29, 216
	vpternlogq zmm12, zmm22, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+7488]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8192]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+6784]
	vpternlogq zmm2, zmm22, zmm29, 216
	vpternlogq zmm13, zmm22, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+7552]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8256]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+6848]
	vpternlogq zmm3, zmm22, zmm29, 216
	vpternlogq zmm14, zmm22, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+7616]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8320]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+6912]
	vpternlogq zmm4, zmm22, zmm29, 216
	vpternlogq zmm15, zmm22, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+7680]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8384]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6976]
	vpternlogq zmm5, zmm22, zmm29, 216
	vpternlogq zmm16, zmm22, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+7744]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8448]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+7040]
	vpternlogq zmm6, zmm22, zmm29, 216
	vpternlogq zmm17, zmm22, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+7808]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8512]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+7104]
	vpternlogq zmm7, zmm22, zmm29, 216
	vpternlogq zmm18, zmm22, zmm29, 216
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+7872]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8576]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+7168]
	vpternlogq zmm8, zmm22, zmm29, 216
	vpternlogq zmm19, zmm22, zmm29, 216
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+7936]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8640]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+7232]
	vpternlogq zmm9, zmm22, zmm29, 216
	vpternlogq zmm20, zmm22, zmm29, 216
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+8000]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8704]
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+7296]
	vpternlogq zmm10, zmm22, zmm29, 216
	vpternlogq zmm21, zmm22, zmm29, 216
	call vg_p521_mul4_z
	vmovdqu64 zmm31, ZMMWORD PTR [r10+256]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+256]
	vmovdqu64 ZMMWORD PTR [rdi+6656], zmm0
	vpermq zmm11, zmm0, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7360]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8064]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+6720], zmm1
	vpermq zmm12, zmm1, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7424]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8128]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+6784], zmm2
	vpermq zmm13, zmm2, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7488]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8192]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+6848], zmm3
	vpermq zmm14, zmm3, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7552]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8256]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+6912], zmm4
	vpermq zmm15, zmm4, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7616]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8320]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+6976], zmm5
	vpermq zmm16, zmm5, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7680]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8384]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+7040], zmm6
	vpermq zmm17, zmm6, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7744]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8448]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+7104], zmm7
	vpermq zmm18, zmm7, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7808]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8512]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+7168], zmm8
	vpermq zmm19, zmm8, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7872]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8576]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm8, zmm31, 216
	vmovdqa64 zmm8, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+7232], zmm9
	vpermq zmm20, zmm9, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7936]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8640]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm9, zmm31, 216
	vmovdqa64 zmm9, zmm22
	vmovdqu64 ZMMWORD PTR [rdi+7296], zmm10
	vpermq zmm21, zmm10, 255
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8000]
	vpermq zmm22, zmm22, 48
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+8704]
	vpternlogq zmm22, zmm23, zmm30, 216
	vpternlogq zmm22, zmm10, zmm31, 216
	vmovdqa64 zmm10, zmm22
	call vg_p521_mul4_z
	vmovdqu64 zmm29, ZMMWORD PTR [r10+320]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+384]
	vpermq zmm11, zmm0, 255
	vpaddq zmm22, zmm0, zmm0
	vpaddq zmm22, zmm22, zmm11
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6656]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm0, zmm22
	vpternlogq zmm11, zmm24, zmm30, 216
	vpternlogq zmm0, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+8768], zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7360]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8064]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm0, zmm22
	vpermq zmm12, zmm1, 255
	vpaddq zmm22, zmm1, zmm1
	vpaddq zmm22, zmm22, zmm12
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6720]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm1, zmm22
	vpternlogq zmm12, zmm24, zmm30, 216
	vpternlogq zmm1, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+8832], zmm1
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7424]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8128]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm1, zmm22
	vpermq zmm13, zmm2, 255
	vpaddq zmm22, zmm2, zmm2
	vpaddq zmm22, zmm22, zmm13
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6784]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm2, zmm22
	vpternlogq zmm13, zmm24, zmm30, 216
	vpternlogq zmm2, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+8896], zmm2
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7488]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8192]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm2, zmm22
	vpermq zmm14, zmm3, 255
	vpaddq zmm22, zmm3, zmm3
	vpaddq zmm22, zmm22, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6848]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm3, zmm22
	vpternlogq zmm14, zmm24, zmm30, 216
	vpternlogq zmm3, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+8960], zmm3
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7552]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8256]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm3, zmm22
	vpermq zmm15, zmm4, 255
	vpaddq zmm22, zmm4, zmm4
	vpaddq zmm22, zmm22, zmm15
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6912]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm4, zmm22
	vpternlogq zmm15, zmm24, zmm30, 216
	vpternlogq zmm4, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9024], zmm4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7616]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8320]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm4, zmm22
	vpermq zmm16, zmm5, 255
	vpaddq zmm22, zmm5, zmm5
	vpaddq zmm22, zmm22, zmm16
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+6976]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm5, zmm22
	vpternlogq zmm16, zmm24, zmm30, 216
	vpternlogq zmm5, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9088], zmm5
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7680]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8384]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm5, zmm22
	vpermq zmm17, zmm6, 255
	vpaddq zmm22, zmm6, zmm6
	vpaddq zmm22, zmm22, zmm17
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+7040]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm6, zmm22
	vpternlogq zmm17, zmm24, zmm30, 216
	vpternlogq zmm6, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9152], zmm6
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7744]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8448]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm6, zmm22
	vpermq zmm18, zmm7, 255
	vpaddq zmm22, zmm7, zmm7
	vpaddq zmm22, zmm22, zmm18
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+7104]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm7, zmm22
	vpternlogq zmm18, zmm24, zmm30, 216
	vpternlogq zmm7, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9216], zmm7
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7808]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8512]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm7, zmm22
	vpermq zmm19, zmm8, 255
	vpaddq zmm22, zmm8, zmm8
	vpaddq zmm22, zmm22, zmm19
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+7168]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm8, zmm22
	vpternlogq zmm19, zmm24, zmm30, 216
	vpternlogq zmm8, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9280], zmm8
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7872]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8576]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm8, zmm22
	vpermq zmm20, zmm9, 255
	vpaddq zmm22, zmm9, zmm9
	vpaddq zmm22, zmm22, zmm20
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+7232]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm9, zmm22
	vpternlogq zmm20, zmm24, zmm30, 216
	vpternlogq zmm9, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9344], zmm9
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7936]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8640]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm9, zmm22
	vpermq zmm21, zmm10, 255
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm22, zmm22, zmm21
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+7296]
	vpsubq zmm22, zmm23, zmm22
	vpsubq zmm24, zmm10, zmm22
	vpternlogq zmm21, zmm24, zmm30, 216
	vpternlogq zmm10, zmm22, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+9408], zmm10
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8000]
	vpermq zmm22, zmm22, 149
	vpternlogq zmm22, zmm23, zmm29, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8704]
	vpternlogq zmm22, zmm24, zmm30, 216
	vmovdqa64 zmm10, zmm22
	call vg_p521_mul4_z
	vmovdqu64 zmm27, ZMMWORD PTR [r10+320]
	vmovdqu64 zmm28, ZMMWORD PTR [r10+384]
	vmovdqu64 zmm29, ZMMWORD PTR [r10+256]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+448]
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8768]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm0, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm0, 255
	vpsubq zmm24, zmm0, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7360]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7360], zmm23
	vpternlogq zmm22, zmm0, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6656]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8064], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8832]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm1, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm1, 255
	vpsubq zmm24, zmm1, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7424]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7424], zmm23
	vpternlogq zmm22, zmm1, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6720]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8128], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8896]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm2, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm2, 255
	vpsubq zmm24, zmm2, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7488]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7488], zmm23
	vpternlogq zmm22, zmm2, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6784]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8192], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+8960]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm3, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm3, 255
	vpsubq zmm24, zmm3, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7552]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7552], zmm23
	vpternlogq zmm22, zmm3, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6848]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8256], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9024]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm4, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm4, 255
	vpsubq zmm24, zmm4, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7616]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7616], zmm23
	vpternlogq zmm22, zmm4, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6912]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8320], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9088]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm5, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm5, 255
	vpsubq zmm24, zmm5, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7680]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7680], zmm23
	vpternlogq zmm22, zmm5, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+6976]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8384], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9152]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm6, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm6, 255
	vpsubq zmm24, zmm6, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7744]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7744], zmm23
	vpternlogq zmm22, zmm6, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7040]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8448], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9216]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm7, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm7, 255
	vpsubq zmm24, zmm7, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7808]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7808], zmm23
	vpternlogq zmm22, zmm7, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7104]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8512], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9280]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm8, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm8, 255
	vpsubq zmm24, zmm8, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7872]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7872], zmm23
	vpternlogq zmm22, zmm8, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7168]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8576], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9344]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm9, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm9, 255
	vpsubq zmm24, zmm9, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7936]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+7936], zmm23
	vpternlogq zmm22, zmm9, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7232]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8640], zmm22
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+9408]
	vmovdqa64 zmm23, zmm22
	vpternlogq zmm23, zmm10, zmm29, 216
	vpermq zmm23, zmm23, 161
	vpermq zmm24, zmm10, 255
	vpsubq zmm24, zmm10, zmm24
	vpternlogq zmm23, zmm24, zmm28, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+8000]
	vpternlogq zmm23, zmm24, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm23
	vpternlogq zmm22, zmm10, zmm27, 216
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+7296]
	vpternlogq zmm22, zmm24, zmm30, 216
	vpermq zmm22, zmm22, 21
	vpsubq zmm22, zmm22, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+8704], zmm22
	cmp rbx, 75
	jne 21b
vzeroupper
pop r15
pop r14
pop r13
pop r12
pop rbp
pop rbx
ret

.bss
.p2align 12
TBL: .skip 1500000
.section .note.GNU-stack,"",@progbits
