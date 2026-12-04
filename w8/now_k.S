.intel_syntax noprefix
.text
.globl o384_sqr
.p2align 5
o384_sqr:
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
.globl o384_mul
.p2align 5
o384_mul:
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
.globl o521_sqr
.p2align 5
o521_sqr:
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
.globl o521_mul
.p2align 5
o521_mul:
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
.globl n521_sqr
.p2align 5
n521_sqr:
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
.globl n521_mul
.p2align 5
n521_mul:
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
.globl n384_sqr
.p2align 5
n384_sqr:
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
.globl n384_mul
.p2align 5
n384_mul:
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
.section .rodata
.p2align 5
sh48: .rept 2
.byte 128,128,128,128,0,1,128,128,128,128,128,128,8,9,128,128
.endr
sh48r: .rept 2
.byte 6,7,128,128,128,128,128,128,14,15,128,128,128,128,128,128
.endr
.section .note.GNU-stack,"",@progbits
