.intel_syntax noprefix
.text
.p2align 6
.globl qh_mulz
qh_mulz:
	vpbroadcastq zmm31, [r10+0]
	vpmadd52huq zmm31, zmm0, zmm8
	vpbroadcastq zmm30, [r10+8]
	vpmadd52huq zmm30, zmm1, zmm8
	vpmadd52huq zmm30, zmm0, zmm9
	vpbroadcastq zmm29, [r10+16]
	vpmadd52huq zmm29, zmm2, zmm8
	vpmadd52huq zmm29, zmm1, zmm9
	vpmadd52huq zmm29, zmm0, zmm10
	vpbroadcastq zmm28, [r10+24]
	vpmadd52huq zmm28, zmm3, zmm8
	vpmadd52huq zmm28, zmm2, zmm9
	vpmadd52huq zmm28, zmm1, zmm10
	vpmadd52huq zmm28, zmm0, zmm11
	vpbroadcastq zmm27, [r10+32]
	vpmadd52huq zmm27, zmm4, zmm8
	vpmadd52huq zmm27, zmm3, zmm9
	vpmadd52huq zmm27, zmm2, zmm10
	vpmadd52huq zmm27, zmm1, zmm11
	vpmadd52huq zmm27, zmm0, zmm12
	vpbroadcastq zmm26, [r10+40]
	vpmadd52huq zmm26, zmm5, zmm8
	vpmadd52huq zmm26, zmm4, zmm9
	vpmadd52huq zmm26, zmm3, zmm10
	vpmadd52huq zmm26, zmm2, zmm11
	vpmadd52huq zmm26, zmm1, zmm12
	vpmadd52huq zmm26, zmm0, zmm13
	vpbroadcastq zmm25, [r10+48]
	vpmadd52huq zmm25, zmm6, zmm8
	vpmadd52huq zmm25, zmm5, zmm9
	vpmadd52huq zmm25, zmm4, zmm10
	vpmadd52huq zmm25, zmm3, zmm11
	vpmadd52huq zmm25, zmm2, zmm12
	vpmadd52huq zmm25, zmm1, zmm13
	vpmadd52huq zmm25, zmm0, zmm14
	vpbroadcastq zmm24, [r10+56]
	vpmadd52huq zmm24, zmm7, zmm8
	vpmadd52huq zmm24, zmm6, zmm9
	vpmadd52huq zmm24, zmm5, zmm10
	vpmadd52huq zmm24, zmm4, zmm11
	vpmadd52huq zmm24, zmm3, zmm12
	vpmadd52huq zmm24, zmm2, zmm13
	vpmadd52huq zmm24, zmm1, zmm14
	vpmadd52huq zmm24, zmm0, zmm15
	vpbroadcastq zmm23, [r10+64]
	vpmadd52huq zmm23, zmm7, zmm9
	vpmadd52huq zmm23, zmm6, zmm10
	vpmadd52huq zmm23, zmm5, zmm11
	vpmadd52huq zmm23, zmm4, zmm12
	vpmadd52huq zmm23, zmm3, zmm13
	vpmadd52huq zmm23, zmm2, zmm14
	vpmadd52huq zmm23, zmm1, zmm15
	vpxorq zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm7, zmm10
	vpmadd52huq zmm22, zmm6, zmm11
	vpmadd52huq zmm22, zmm5, zmm12
	vpmadd52huq zmm22, zmm4, zmm13
	vpmadd52huq zmm22, zmm3, zmm14
	vpmadd52huq zmm22, zmm2, zmm15
	vpbroadcastq zmm21, [r10+72]
	vpsubq zmm22, zmm22, zmm21
	vpxorq zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm7, zmm11
	vpmadd52huq zmm21, zmm6, zmm12
	vpmadd52huq zmm21, zmm5, zmm13
	vpmadd52huq zmm21, zmm4, zmm14
	vpmadd52huq zmm21, zmm3, zmm15
	vpbroadcastq zmm20, [r10+80]
	vpsubq zmm21, zmm21, zmm20
	vpxorq zmm20, zmm20, zmm20
	vpmadd52huq zmm20, zmm7, zmm12
	vpmadd52huq zmm20, zmm6, zmm13
	vpmadd52huq zmm20, zmm5, zmm14
	vpmadd52huq zmm20, zmm4, zmm15
	vpbroadcastq zmm19, [r10+88]
	vpsubq zmm20, zmm20, zmm19
	vpxorq zmm19, zmm19, zmm19
	vpmadd52huq zmm19, zmm7, zmm13
	vpmadd52huq zmm19, zmm6, zmm14
	vpmadd52huq zmm19, zmm5, zmm15
	vpbroadcastq zmm18, [r10+96]
	vpsubq zmm19, zmm19, zmm18
	vpxorq zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm7, zmm14
	vpmadd52huq zmm18, zmm6, zmm15
	vpbroadcastq zmm17, [r10+104]
	vpsubq zmm18, zmm18, zmm17
	vpxorq zmm17, zmm17, zmm17
	vpmadd52huq zmm17, zmm7, zmm15
	vpbroadcastq zmm16, [r10+112]
	vpsubq zmm17, zmm17, zmm16
	vpbroadcastq zmm16, [r10+240]
	vpmadd52luq zmm16, zmm0, zmm8
	vmovdqu64 [rdi+1760], zmm16
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm1, zmm8
	vpmadd52luq zmm16, zmm0, zmm9
	vpsllq zmm31, zmm31, 4
	vpaddq zmm31, zmm16, zmm31
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm2, zmm8
	vpmadd52luq zmm16, zmm1, zmm9
	vpmadd52luq zmm16, zmm0, zmm10
	vpsllq zmm30, zmm30, 4
	vpaddq zmm30, zmm16, zmm30
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm3, zmm8
	vpmadd52luq zmm16, zmm2, zmm9
	vpmadd52luq zmm16, zmm1, zmm10
	vpmadd52luq zmm16, zmm0, zmm11
	vpsllq zmm29, zmm29, 4
	vpaddq zmm29, zmm16, zmm29
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm4, zmm8
	vpmadd52luq zmm16, zmm3, zmm9
	vpmadd52luq zmm16, zmm2, zmm10
	vpmadd52luq zmm16, zmm1, zmm11
	vpmadd52luq zmm16, zmm0, zmm12
	vpsllq zmm28, zmm28, 4
	vpaddq zmm28, zmm16, zmm28
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm5, zmm8
	vpmadd52luq zmm16, zmm4, zmm9
	vpmadd52luq zmm16, zmm3, zmm10
	vpmadd52luq zmm16, zmm2, zmm11
	vpmadd52luq zmm16, zmm1, zmm12
	vpmadd52luq zmm16, zmm0, zmm13
	vpsllq zmm27, zmm27, 4
	vpaddq zmm27, zmm16, zmm27
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm6, zmm8
	vpmadd52luq zmm16, zmm5, zmm9
	vpmadd52luq zmm16, zmm4, zmm10
	vpmadd52luq zmm16, zmm3, zmm11
	vpmadd52luq zmm16, zmm2, zmm12
	vpmadd52luq zmm16, zmm1, zmm13
	vpmadd52luq zmm16, zmm0, zmm14
	vpsllq zmm26, zmm26, 4
	vpaddq zmm26, zmm16, zmm26
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm8
	vpmadd52luq zmm16, zmm6, zmm9
	vpmadd52luq zmm16, zmm5, zmm10
	vpmadd52luq zmm16, zmm4, zmm11
	vpmadd52luq zmm16, zmm3, zmm12
	vpmadd52luq zmm16, zmm2, zmm13
	vpmadd52luq zmm16, zmm1, zmm14
	vpmadd52luq zmm16, zmm0, zmm15
	vpsllq zmm25, zmm25, 4
	vpaddq zmm25, zmm16, zmm25
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm9
	vpmadd52luq zmm16, zmm6, zmm10
	vpmadd52luq zmm16, zmm5, zmm11
	vpmadd52luq zmm16, zmm4, zmm12
	vpmadd52luq zmm16, zmm3, zmm13
	vpmadd52luq zmm16, zmm2, zmm14
	vpmadd52luq zmm16, zmm1, zmm15
	vpsllq zmm24, zmm24, 4
	vpaddq zmm24, zmm16, zmm24
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm10
	vpmadd52luq zmm16, zmm6, zmm11
	vpmadd52luq zmm16, zmm5, zmm12
	vpmadd52luq zmm16, zmm4, zmm13
	vpmadd52luq zmm16, zmm3, zmm14
	vpmadd52luq zmm16, zmm2, zmm15
	vpsllq zmm23, zmm23, 4
	vpaddq zmm23, zmm16, zmm23
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm11
	vpmadd52luq zmm16, zmm6, zmm12
	vpmadd52luq zmm16, zmm5, zmm13
	vpmadd52luq zmm16, zmm4, zmm14
	vpmadd52luq zmm16, zmm3, zmm15
	vpsllq zmm22, zmm22, 4
	vpaddq zmm22, zmm16, zmm22
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm12
	vpmadd52luq zmm16, zmm6, zmm13
	vpmadd52luq zmm16, zmm5, zmm14
	vpmadd52luq zmm16, zmm4, zmm15
	vpsllq zmm21, zmm21, 4
	vpaddq zmm21, zmm16, zmm21
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm13
	vpmadd52luq zmm16, zmm6, zmm14
	vpmadd52luq zmm16, zmm5, zmm15
	vpsllq zmm20, zmm20, 4
	vpaddq zmm20, zmm16, zmm20
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm14
	vpmadd52luq zmm16, zmm6, zmm15
	vpsllq zmm19, zmm19, 4
	vpaddq zmm19, zmm16, zmm19
	vpxorq zmm16, zmm16, zmm16
	vpmadd52luq zmm16, zmm7, zmm15
	vpsllq zmm18, zmm18, 4
	vpaddq zmm18, zmm16, zmm18
	vpsllq zmm17, zmm17, 4
	vpmadd52luq zmm24, zmm18, QWORD PTR [r10+256]{1to8}
	vpaddq zmm24, zmm24, zmm18
	vpmadd52luq zmm23, zmm17, QWORD PTR [r10+256]{1to8}
	vpaddq zmm23, zmm23, zmm17
	vpsraq zmm16, zmm18, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm23, zmm23, zmm16
	vpsraq zmm16, zmm17, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm22, zmm22, zmm16
	vpaddq zmm25, zmm25, zmm17
	vpaddq zmm25, zmm25, zmm19
	vpsraq zmm16, zmm25, 32
	vpsubq zmm17, zmm19, zmm17
	vpaddq zmm17, zmm16, zmm17
	vpsrlq zmm16, zmm17, 16
	vpaddq zmm24, zmm24, zmm16
	vmovdqu64 zmm16, [rdi+1760]
	vpaddq zmm16, zmm16, zmm24
	vpsraq zmm15, zmm16, 32
	vpsubq zmm15, zmm15, zmm24
	vpaddq zmm31, zmm31, zmm23
	vpsraq zmm14, zmm31, 32
	vpsubq zmm14, zmm14, zmm23
	vpaddq zmm30, zmm30, zmm22
	vpaddq zmm30, zmm30, zmm24
	vpsraq zmm13, zmm30, 32
	vpsubq zmm24, zmm24, zmm22
	vpaddq zmm24, zmm13, zmm24
	vpaddq zmm29, zmm29, zmm21
	vpaddq zmm29, zmm29, zmm23
	vpsraq zmm13, zmm29, 32
	vpsubq zmm23, zmm23, zmm21
	vpaddq zmm23, zmm13, zmm23
	vpaddq zmm28, zmm28, zmm20
	vpaddq zmm28, zmm28, zmm22
	vpsraq zmm13, zmm28, 32
	vpsubq zmm22, zmm22, zmm20
	vpaddq zmm22, zmm13, zmm22
	vpaddq zmm27, zmm27, zmm19
	vpaddq zmm27, zmm27, zmm21
	vpsraq zmm13, zmm27, 32
	vpsubq zmm21, zmm21, zmm19
	vpaddq zmm21, zmm13, zmm21
	vpaddq zmm26, zmm26, zmm18
	vpaddq zmm26, zmm26, zmm20
	vpsraq zmm19, zmm26, 32
	vpsubq zmm20, zmm20, zmm18
	vpaddq zmm20, zmm19, zmm20
	vpbroadcastq zmm19, [r10+264]
	vpandq zmm19, zmm16, zmm19
	vbroadcasti32x4 zmm18, [r10+272]
	vpshufb zmm18, zmm15, zmm18
	vpaddq zmm0, zmm19, zmm18
	vpbroadcastq zmm19, [r10+264]
	vpandq zmm19, zmm31, zmm19
	vbroadcasti32x4 zmm31, [r10+272]
	vpshufb zmm31, zmm14, zmm31
	vpaddq zmm31, zmm19, zmm31
	vpsrlq zmm19, zmm15, 16
	vpaddq zmm1, zmm31, zmm19
	vpbroadcastq zmm31, [r10+264]
	vpandq zmm31, zmm30, zmm31
	vbroadcasti32x4 zmm30, [r10+272]
	vpshufb zmm30, zmm24, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm14, 16
	vpaddq zmm2, zmm31, zmm30
	vpbroadcastq zmm31, [r10+264]
	vpandq zmm31, zmm29, zmm31
	vbroadcasti32x4 zmm30, [r10+272]
	vpshufb zmm30, zmm23, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm24, 16
	vpaddq zmm3, zmm31, zmm30
	vpbroadcastq zmm31, [r10+264]
	vpandq zmm31, zmm28, zmm31
	vbroadcasti32x4 zmm30, [r10+272]
	vpshufb zmm30, zmm22, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm23, 16
	vpaddq zmm4, zmm31, zmm30
	vpbroadcastq zmm31, [r10+264]
	vpandq zmm31, zmm27, zmm31
	vbroadcasti32x4 zmm30, [r10+272]
	vpshufb zmm30, zmm21, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm22, 16
	vpaddq zmm5, zmm31, zmm30
	vpbroadcastq zmm31, [r10+264]
	vpandq zmm31, zmm26, zmm31
	vbroadcasti32x4 zmm30, [r10+272]
	vpshufb zmm30, zmm20, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm21, 16
	vpaddq zmm6, zmm31, zmm30
	vpbroadcastq zmm31, [r10+264]
	vpandq zmm31, zmm25, zmm31
	vbroadcasti32x4 zmm30, [r10+272]
	vpshufb zmm30, zmm17, zmm30
	vpaddq zmm31, zmm31, zmm30
	vpsrlq zmm30, zmm20, 16
	vpaddq zmm7, zmm31, zmm30

 ret
.p2align 6
.globl qh_sqrz
qh_sqrz:
	vpaddq zmm31, zmm0, zmm0
	vpaddq zmm30, zmm1, zmm1
	vpaddq zmm29, zmm2, zmm2
	vpaddq zmm28, zmm3, zmm3
	vpaddq zmm27, zmm4, zmm4
	vpaddq zmm26, zmm5, zmm5
	vpaddq zmm25, zmm6, zmm6
	vpbroadcastq zmm24, [r10+120]
	vpmadd52huq zmm24, zmm0, zmm0
	vpbroadcastq zmm23, [r10+128]
	vpmadd52huq zmm23, zmm31, zmm1
	vpbroadcastq zmm22, [r10+136]
	vpmadd52huq zmm22, zmm1, zmm1
	vpmadd52huq zmm22, zmm31, zmm2
	vpbroadcastq zmm21, [r10+144]
	vpmadd52huq zmm21, zmm30, zmm2
	vpmadd52huq zmm21, zmm31, zmm3
	vpbroadcastq zmm20, [r10+152]
	vpmadd52huq zmm20, zmm2, zmm2
	vpmadd52huq zmm20, zmm30, zmm3
	vpmadd52huq zmm20, zmm31, zmm4
	vpbroadcastq zmm19, [r10+160]
	vpmadd52huq zmm19, zmm29, zmm3
	vpmadd52huq zmm19, zmm30, zmm4
	vpmadd52huq zmm19, zmm31, zmm5
	vpbroadcastq zmm18, [r10+168]
	vpmadd52huq zmm18, zmm3, zmm3
	vpmadd52huq zmm18, zmm29, zmm4
	vpmadd52huq zmm18, zmm30, zmm5
	vpmadd52huq zmm18, zmm31, zmm6
	vpbroadcastq zmm17, [r10+176]
	vpmadd52huq zmm17, zmm28, zmm4
	vpmadd52huq zmm17, zmm29, zmm5
	vpmadd52huq zmm17, zmm30, zmm6
	vpmadd52huq zmm17, zmm31, zmm7
	vpbroadcastq zmm16, [r10+184]
	vpmadd52huq zmm16, zmm4, zmm4
	vpmadd52huq zmm16, zmm28, zmm5
	vpmadd52huq zmm16, zmm29, zmm6
	vpmadd52huq zmm16, zmm30, zmm7
	vpxorq zmm15, zmm15, zmm15
	vpmadd52huq zmm15, zmm27, zmm5
	vpmadd52huq zmm15, zmm28, zmm6
	vpmadd52huq zmm15, zmm29, zmm7
	vpbroadcastq zmm14, [r10+192]
	vpsubq zmm15, zmm15, zmm14
	vpxorq zmm14, zmm14, zmm14
	vpmadd52huq zmm14, zmm5, zmm5
	vpmadd52huq zmm14, zmm27, zmm6
	vpmadd52huq zmm14, zmm28, zmm7
	vpbroadcastq zmm13, [r10+200]
	vpsubq zmm14, zmm14, zmm13
	vpxorq zmm13, zmm13, zmm13
	vpmadd52huq zmm13, zmm26, zmm6
	vpmadd52huq zmm13, zmm27, zmm7
	vpbroadcastq zmm12, [r10+208]
	vpsubq zmm13, zmm13, zmm12
	vpxorq zmm12, zmm12, zmm12
	vpmadd52huq zmm12, zmm6, zmm6
	vpmadd52huq zmm12, zmm26, zmm7
	vpbroadcastq zmm11, [r10+216]
	vpsubq zmm12, zmm12, zmm11
	vpxorq zmm11, zmm11, zmm11
	vpmadd52huq zmm11, zmm25, zmm7
	vpbroadcastq zmm10, [r10+224]
	vpsubq zmm11, zmm11, zmm10
	vpxorq zmm10, zmm10, zmm10
	vpmadd52huq zmm10, zmm7, zmm7
	vpbroadcastq zmm9, [r10+232]
	vpsubq zmm10, zmm10, zmm9
	vpbroadcastq zmm9, [r10+248]
	vpmadd52luq zmm9, zmm0, zmm0
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm31, zmm1
	vpsllq zmm24, zmm24, 4
	vpaddq zmm24, zmm8, zmm24
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm1, zmm1
	vpmadd52luq zmm8, zmm31, zmm2
	vpsllq zmm23, zmm23, 4
	vpaddq zmm23, zmm8, zmm23
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm30, zmm2
	vpmadd52luq zmm8, zmm31, zmm3
	vpsllq zmm22, zmm22, 4
	vpaddq zmm22, zmm8, zmm22
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm2, zmm2
	vpmadd52luq zmm8, zmm30, zmm3
	vpmadd52luq zmm8, zmm31, zmm4
	vpsllq zmm21, zmm21, 4
	vpaddq zmm21, zmm8, zmm21
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm29, zmm3
	vpmadd52luq zmm8, zmm30, zmm4
	vpmadd52luq zmm8, zmm31, zmm5
	vpsllq zmm20, zmm20, 4
	vpaddq zmm20, zmm8, zmm20
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm3, zmm3
	vpmadd52luq zmm8, zmm29, zmm4
	vpmadd52luq zmm8, zmm30, zmm5
	vpmadd52luq zmm8, zmm31, zmm6
	vpsllq zmm19, zmm19, 4
	vpaddq zmm19, zmm8, zmm19
	vpxorq zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm28, zmm4
	vpmadd52luq zmm8, zmm29, zmm5
	vpmadd52luq zmm8, zmm30, zmm6
	vpmadd52luq zmm8, zmm31, zmm7
	vpsllq zmm31, zmm18, 4
	vpaddq zmm31, zmm8, zmm31
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm4, zmm4
	vpmadd52luq zmm18, zmm28, zmm5
	vpmadd52luq zmm18, zmm29, zmm6
	vpmadd52luq zmm18, zmm30, zmm7
	vpsllq zmm30, zmm17, 4
	vpaddq zmm30, zmm18, zmm30
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm27, zmm5
	vpmadd52luq zmm18, zmm28, zmm6
	vpmadd52luq zmm18, zmm29, zmm7
	vpsllq zmm29, zmm16, 4
	vpaddq zmm29, zmm18, zmm29
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm5, zmm5
	vpmadd52luq zmm18, zmm27, zmm6
	vpmadd52luq zmm18, zmm28, zmm7
	vpsllq zmm28, zmm15, 4
	vpaddq zmm28, zmm18, zmm28
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm26, zmm6
	vpmadd52luq zmm18, zmm27, zmm7
	vpsllq zmm27, zmm14, 4
	vpaddq zmm27, zmm18, zmm27
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm6, zmm6
	vpmadd52luq zmm18, zmm26, zmm7
	vpsllq zmm26, zmm13, 4
	vpaddq zmm26, zmm18, zmm26
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm25, zmm7
	vpsllq zmm25, zmm12, 4
	vpaddq zmm25, zmm18, zmm25
	vpxorq zmm18, zmm18, zmm18
	vpmadd52luq zmm18, zmm7, zmm7
	vpsllq zmm17, zmm11, 4
	vpaddq zmm18, zmm18, zmm17
	vpsllq zmm17, zmm10, 4
	vpmadd52luq zmm30, zmm18, QWORD PTR [r10+256]{1to8}
	vpaddq zmm30, zmm30, zmm18
	vpmadd52luq zmm29, zmm17, QWORD PTR [r10+256]{1to8}
	vpaddq zmm29, zmm29, zmm17
	vpsraq zmm16, zmm18, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm29, zmm29, zmm16
	vpsraq zmm16, zmm17, 20
	vpsllq zmm16, zmm16, 4
	vpaddq zmm28, zmm28, zmm16
	vpaddq zmm31, zmm31, zmm17
	vpaddq zmm31, zmm31, zmm25
	vpsraq zmm16, zmm31, 32
	vpsubq zmm17, zmm25, zmm17
	vpaddq zmm17, zmm16, zmm17
	vpsrlq zmm16, zmm17, 16
	vpaddq zmm30, zmm30, zmm16
	vpaddq zmm16, zmm9, zmm30
	vpsraq zmm15, zmm16, 32
	vpsubq zmm15, zmm15, zmm30
	vpaddq zmm24, zmm24, zmm29
	vpsraq zmm14, zmm24, 32
	vpsubq zmm14, zmm14, zmm29
	vpaddq zmm23, zmm23, zmm28
	vpaddq zmm23, zmm23, zmm30
	vpsraq zmm13, zmm23, 32
	vpsubq zmm30, zmm30, zmm28
	vpaddq zmm30, zmm13, zmm30
	vpaddq zmm22, zmm22, zmm27
	vpaddq zmm22, zmm22, zmm29
	vpsraq zmm13, zmm22, 32
	vpsubq zmm29, zmm29, zmm27
	vpaddq zmm29, zmm13, zmm29
	vpaddq zmm21, zmm21, zmm26
	vpaddq zmm21, zmm21, zmm28
	vpsraq zmm13, zmm21, 32
	vpsubq zmm28, zmm28, zmm26
	vpaddq zmm28, zmm13, zmm28
	vpaddq zmm20, zmm20, zmm25
	vpaddq zmm20, zmm20, zmm27
	vpsraq zmm13, zmm20, 32
	vpsubq zmm27, zmm27, zmm25
	vpaddq zmm27, zmm13, zmm27
	vpaddq zmm25, zmm19, zmm18
	vpaddq zmm25, zmm25, zmm26
	vpsraq zmm19, zmm25, 32
	vpsubq zmm26, zmm26, zmm18
	vpaddq zmm26, zmm19, zmm26
	vpbroadcastq zmm19, [r10+264]
	vpandq zmm19, zmm16, zmm19
	vbroadcasti32x4 zmm18, [r10+272]
	vpshufb zmm18, zmm15, zmm18
	vpaddq zmm0, zmm19, zmm18
	vpbroadcastq zmm19, [r10+264]
	vpandq zmm19, zmm24, zmm19
	vbroadcasti32x4 zmm24, [r10+272]
	vpshufb zmm24, zmm14, zmm24
	vpaddq zmm24, zmm19, zmm24
	vpsrlq zmm19, zmm15, 16
	vpaddq zmm1, zmm24, zmm19
	vpbroadcastq zmm24, [r10+264]
	vpandq zmm24, zmm23, zmm24
	vbroadcasti32x4 zmm23, [r10+272]
	vpshufb zmm23, zmm30, zmm23
	vpaddq zmm24, zmm24, zmm23
	vpsrlq zmm23, zmm14, 16
	vpaddq zmm2, zmm24, zmm23
	vpbroadcastq zmm24, [r10+264]
	vpandq zmm24, zmm22, zmm24
	vbroadcasti32x4 zmm23, [r10+272]
	vpshufb zmm23, zmm29, zmm23
	vpaddq zmm24, zmm24, zmm23
	vpsrlq zmm30, zmm30, 16
	vpaddq zmm3, zmm24, zmm30
	vpbroadcastq zmm30, [r10+264]
	vpandq zmm30, zmm21, zmm30
	vbroadcasti32x4 zmm24, [r10+272]
	vpshufb zmm24, zmm28, zmm24
	vpaddq zmm30, zmm30, zmm24
	vpsrlq zmm29, zmm29, 16
	vpaddq zmm4, zmm30, zmm29
	vpbroadcastq zmm30, [r10+264]
	vpandq zmm30, zmm20, zmm30
	vbroadcasti32x4 zmm29, [r10+272]
	vpshufb zmm29, zmm27, zmm29
	vpaddq zmm30, zmm30, zmm29
	vpsrlq zmm29, zmm28, 16
	vpaddq zmm5, zmm30, zmm29
	vpbroadcastq zmm30, [r10+264]
	vpandq zmm30, zmm25, zmm30
	vbroadcasti32x4 zmm29, [r10+272]
	vpshufb zmm29, zmm26, zmm29
	vpaddq zmm30, zmm30, zmm29
	vpsrlq zmm29, zmm27, 16
	vpaddq zmm6, zmm30, zmm29
	vpbroadcastq zmm30, [r10+264]
	vpandq zmm30, zmm31, zmm30
	vbroadcasti32x4 zmm31, [r10+272]
	vpshufb zmm31, zmm17, zmm31
	vpaddq zmm31, zmm30, zmm31
	vpsrlq zmm30, zmm26, 16
	vpaddq zmm7, zmm31, zmm30

 ret
.p2align 6
.globl qh_muly
qh_muly:
	vpbroadcastq ymm31, [r10+0]
	vpmadd52huq ymm31, ymm0, ymm8
	vpbroadcastq ymm30, [r10+8]
	vpmadd52huq ymm30, ymm1, ymm8
	vpmadd52huq ymm30, ymm0, ymm9
	vpbroadcastq ymm29, [r10+16]
	vpmadd52huq ymm29, ymm2, ymm8
	vpmadd52huq ymm29, ymm1, ymm9
	vpmadd52huq ymm29, ymm0, ymm10
	vpbroadcastq ymm28, [r10+24]
	vpmadd52huq ymm28, ymm3, ymm8
	vpmadd52huq ymm28, ymm2, ymm9
	vpmadd52huq ymm28, ymm1, ymm10
	vpmadd52huq ymm28, ymm0, ymm11
	vpbroadcastq ymm27, [r10+32]
	vpmadd52huq ymm27, ymm4, ymm8
	vpmadd52huq ymm27, ymm3, ymm9
	vpmadd52huq ymm27, ymm2, ymm10
	vpmadd52huq ymm27, ymm1, ymm11
	vpmadd52huq ymm27, ymm0, ymm12
	vpbroadcastq ymm26, [r10+40]
	vpmadd52huq ymm26, ymm5, ymm8
	vpmadd52huq ymm26, ymm4, ymm9
	vpmadd52huq ymm26, ymm3, ymm10
	vpmadd52huq ymm26, ymm2, ymm11
	vpmadd52huq ymm26, ymm1, ymm12
	vpmadd52huq ymm26, ymm0, ymm13
	vpbroadcastq ymm25, [r10+48]
	vpmadd52huq ymm25, ymm6, ymm8
	vpmadd52huq ymm25, ymm5, ymm9
	vpmadd52huq ymm25, ymm4, ymm10
	vpmadd52huq ymm25, ymm3, ymm11
	vpmadd52huq ymm25, ymm2, ymm12
	vpmadd52huq ymm25, ymm1, ymm13
	vpmadd52huq ymm25, ymm0, ymm14
	vpbroadcastq ymm24, [r10+56]
	vpmadd52huq ymm24, ymm7, ymm8
	vpmadd52huq ymm24, ymm6, ymm9
	vpmadd52huq ymm24, ymm5, ymm10
	vpmadd52huq ymm24, ymm4, ymm11
	vpmadd52huq ymm24, ymm3, ymm12
	vpmadd52huq ymm24, ymm2, ymm13
	vpmadd52huq ymm24, ymm1, ymm14
	vpmadd52huq ymm24, ymm0, ymm15
	vpbroadcastq ymm23, [r10+64]
	vpmadd52huq ymm23, ymm7, ymm9
	vpmadd52huq ymm23, ymm6, ymm10
	vpmadd52huq ymm23, ymm5, ymm11
	vpmadd52huq ymm23, ymm4, ymm12
	vpmadd52huq ymm23, ymm3, ymm13
	vpmadd52huq ymm23, ymm2, ymm14
	vpmadd52huq ymm23, ymm1, ymm15
	vpxorq ymm22, ymm22, ymm22
	vpmadd52huq ymm22, ymm7, ymm10
	vpmadd52huq ymm22, ymm6, ymm11
	vpmadd52huq ymm22, ymm5, ymm12
	vpmadd52huq ymm22, ymm4, ymm13
	vpmadd52huq ymm22, ymm3, ymm14
	vpmadd52huq ymm22, ymm2, ymm15
	vpbroadcastq ymm21, [r10+72]
	vpsubq ymm22, ymm22, ymm21
	vpxorq ymm21, ymm21, ymm21
	vpmadd52huq ymm21, ymm7, ymm11
	vpmadd52huq ymm21, ymm6, ymm12
	vpmadd52huq ymm21, ymm5, ymm13
	vpmadd52huq ymm21, ymm4, ymm14
	vpmadd52huq ymm21, ymm3, ymm15
	vpbroadcastq ymm20, [r10+80]
	vpsubq ymm21, ymm21, ymm20
	vpxorq ymm20, ymm20, ymm20
	vpmadd52huq ymm20, ymm7, ymm12
	vpmadd52huq ymm20, ymm6, ymm13
	vpmadd52huq ymm20, ymm5, ymm14
	vpmadd52huq ymm20, ymm4, ymm15
	vpbroadcastq ymm19, [r10+88]
	vpsubq ymm20, ymm20, ymm19
	vpxorq ymm19, ymm19, ymm19
	vpmadd52huq ymm19, ymm7, ymm13
	vpmadd52huq ymm19, ymm6, ymm14
	vpmadd52huq ymm19, ymm5, ymm15
	vpbroadcastq ymm18, [r10+96]
	vpsubq ymm19, ymm19, ymm18
	vpxorq ymm18, ymm18, ymm18
	vpmadd52huq ymm18, ymm7, ymm14
	vpmadd52huq ymm18, ymm6, ymm15
	vpbroadcastq ymm17, [r10+104]
	vpsubq ymm18, ymm18, ymm17
	vpxorq ymm17, ymm17, ymm17
	vpmadd52huq ymm17, ymm7, ymm15
	vpbroadcastq ymm16, [r10+112]
	vpsubq ymm17, ymm17, ymm16
	vpbroadcastq ymm16, [r10+240]
	vpmadd52luq ymm16, ymm0, ymm8
	vmovdqu64 [rdi+1760], ymm16
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm1, ymm8
	vpmadd52luq ymm16, ymm0, ymm9
	vpsllq ymm31, ymm31, 4
	vpaddq ymm31, ymm16, ymm31
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm2, ymm8
	vpmadd52luq ymm16, ymm1, ymm9
	vpmadd52luq ymm16, ymm0, ymm10
	vpsllq ymm30, ymm30, 4
	vpaddq ymm30, ymm16, ymm30
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm3, ymm8
	vpmadd52luq ymm16, ymm2, ymm9
	vpmadd52luq ymm16, ymm1, ymm10
	vpmadd52luq ymm16, ymm0, ymm11
	vpsllq ymm29, ymm29, 4
	vpaddq ymm29, ymm16, ymm29
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm4, ymm8
	vpmadd52luq ymm16, ymm3, ymm9
	vpmadd52luq ymm16, ymm2, ymm10
	vpmadd52luq ymm16, ymm1, ymm11
	vpmadd52luq ymm16, ymm0, ymm12
	vpsllq ymm28, ymm28, 4
	vpaddq ymm28, ymm16, ymm28
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm5, ymm8
	vpmadd52luq ymm16, ymm4, ymm9
	vpmadd52luq ymm16, ymm3, ymm10
	vpmadd52luq ymm16, ymm2, ymm11
	vpmadd52luq ymm16, ymm1, ymm12
	vpmadd52luq ymm16, ymm0, ymm13
	vpsllq ymm27, ymm27, 4
	vpaddq ymm27, ymm16, ymm27
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm6, ymm8
	vpmadd52luq ymm16, ymm5, ymm9
	vpmadd52luq ymm16, ymm4, ymm10
	vpmadd52luq ymm16, ymm3, ymm11
	vpmadd52luq ymm16, ymm2, ymm12
	vpmadd52luq ymm16, ymm1, ymm13
	vpmadd52luq ymm16, ymm0, ymm14
	vpsllq ymm26, ymm26, 4
	vpaddq ymm26, ymm16, ymm26
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm8
	vpmadd52luq ymm16, ymm6, ymm9
	vpmadd52luq ymm16, ymm5, ymm10
	vpmadd52luq ymm16, ymm4, ymm11
	vpmadd52luq ymm16, ymm3, ymm12
	vpmadd52luq ymm16, ymm2, ymm13
	vpmadd52luq ymm16, ymm1, ymm14
	vpmadd52luq ymm16, ymm0, ymm15
	vpsllq ymm25, ymm25, 4
	vpaddq ymm25, ymm16, ymm25
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm9
	vpmadd52luq ymm16, ymm6, ymm10
	vpmadd52luq ymm16, ymm5, ymm11
	vpmadd52luq ymm16, ymm4, ymm12
	vpmadd52luq ymm16, ymm3, ymm13
	vpmadd52luq ymm16, ymm2, ymm14
	vpmadd52luq ymm16, ymm1, ymm15
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm16, ymm24
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm10
	vpmadd52luq ymm16, ymm6, ymm11
	vpmadd52luq ymm16, ymm5, ymm12
	vpmadd52luq ymm16, ymm4, ymm13
	vpmadd52luq ymm16, ymm3, ymm14
	vpmadd52luq ymm16, ymm2, ymm15
	vpsllq ymm23, ymm23, 4
	vpaddq ymm23, ymm16, ymm23
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm11
	vpmadd52luq ymm16, ymm6, ymm12
	vpmadd52luq ymm16, ymm5, ymm13
	vpmadd52luq ymm16, ymm4, ymm14
	vpmadd52luq ymm16, ymm3, ymm15
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm16, ymm22
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm12
	vpmadd52luq ymm16, ymm6, ymm13
	vpmadd52luq ymm16, ymm5, ymm14
	vpmadd52luq ymm16, ymm4, ymm15
	vpsllq ymm21, ymm21, 4
	vpaddq ymm21, ymm16, ymm21
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm13
	vpmadd52luq ymm16, ymm6, ymm14
	vpmadd52luq ymm16, ymm5, ymm15
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm16, ymm20
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm14
	vpmadd52luq ymm16, ymm6, ymm15
	vpsllq ymm19, ymm19, 4
	vpaddq ymm19, ymm16, ymm19
	vpxorq ymm16, ymm16, ymm16
	vpmadd52luq ymm16, ymm7, ymm15
	vpsllq ymm18, ymm18, 4
	vpaddq ymm18, ymm16, ymm18
	vpsllq ymm17, ymm17, 4
	vpmadd52luq ymm24, ymm18, QWORD PTR [r10+256]{1to4}
	vpaddq ymm24, ymm24, ymm18
	vpmadd52luq ymm23, ymm17, QWORD PTR [r10+256]{1to4}
	vpaddq ymm23, ymm23, ymm17
	vpsraq ymm16, ymm18, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm23, ymm23, ymm16
	vpsraq ymm16, ymm17, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm22, ymm22, ymm16
	vpaddq ymm25, ymm25, ymm17
	vpaddq ymm25, ymm25, ymm19
	vpsraq ymm16, ymm25, 32
	vpsubq ymm17, ymm19, ymm17
	vpaddq ymm17, ymm16, ymm17
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm24, ymm24, ymm16
	vmovdqu64 ymm16, [rdi+1760]
	vpaddq ymm16, ymm16, ymm24
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm24
	vpaddq ymm31, ymm31, ymm23
	vpsraq ymm14, ymm31, 32
	vpsubq ymm14, ymm14, ymm23
	vpaddq ymm30, ymm30, ymm22
	vpaddq ymm30, ymm30, ymm24
	vpsraq ymm13, ymm30, 32
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm13, ymm24
	vpaddq ymm29, ymm29, ymm21
	vpaddq ymm29, ymm29, ymm23
	vpsraq ymm13, ymm29, 32
	vpsubq ymm23, ymm23, ymm21
	vpaddq ymm23, ymm13, ymm23
	vpaddq ymm28, ymm28, ymm20
	vpaddq ymm28, ymm28, ymm22
	vpsraq ymm13, ymm28, 32
	vpsubq ymm22, ymm22, ymm20
	vpaddq ymm22, ymm13, ymm22
	vpaddq ymm27, ymm27, ymm19
	vpaddq ymm27, ymm27, ymm21
	vpsraq ymm13, ymm27, 32
	vpsubq ymm21, ymm21, ymm19
	vpaddq ymm21, ymm13, ymm21
	vpaddq ymm26, ymm26, ymm18
	vpaddq ymm26, ymm26, ymm20
	vpsraq ymm19, ymm26, 32
	vpsubq ymm20, ymm20, ymm18
	vpaddq ymm20, ymm19, ymm20
	vpbroadcastq ymm19, [r10+264]
	vpandq ymm19, ymm16, ymm19
	vbroadcasti32x4 ymm18, [r10+272]
	vpshufb ymm18, ymm15, ymm18
	vpaddq ymm0, ymm19, ymm18
	vpbroadcastq ymm19, [r10+264]
	vpandq ymm19, ymm31, ymm19
	vbroadcasti32x4 ymm31, [r10+272]
	vpshufb ymm31, ymm14, ymm31
	vpaddq ymm31, ymm19, ymm31
	vpsrlq ymm19, ymm15, 16
	vpaddq ymm1, ymm31, ymm19
	vpbroadcastq ymm31, [r10+264]
	vpandq ymm31, ymm30, ymm31
	vbroadcasti32x4 ymm30, [r10+272]
	vpshufb ymm30, ymm24, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm14, 16
	vpaddq ymm2, ymm31, ymm30
	vpbroadcastq ymm31, [r10+264]
	vpandq ymm31, ymm29, ymm31
	vbroadcasti32x4 ymm30, [r10+272]
	vpshufb ymm30, ymm23, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm24, 16
	vpaddq ymm3, ymm31, ymm30
	vpbroadcastq ymm31, [r10+264]
	vpandq ymm31, ymm28, ymm31
	vbroadcasti32x4 ymm30, [r10+272]
	vpshufb ymm30, ymm22, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm23, 16
	vpaddq ymm4, ymm31, ymm30
	vpbroadcastq ymm31, [r10+264]
	vpandq ymm31, ymm27, ymm31
	vbroadcasti32x4 ymm30, [r10+272]
	vpshufb ymm30, ymm21, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm22, 16
	vpaddq ymm5, ymm31, ymm30
	vpbroadcastq ymm31, [r10+264]
	vpandq ymm31, ymm26, ymm31
	vbroadcasti32x4 ymm30, [r10+272]
	vpshufb ymm30, ymm20, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm21, 16
	vpaddq ymm6, ymm31, ymm30
	vpbroadcastq ymm31, [r10+264]
	vpandq ymm31, ymm25, ymm31
	vbroadcasti32x4 ymm30, [r10+272]
	vpshufb ymm30, ymm17, ymm30
	vpaddq ymm31, ymm31, ymm30
	vpsrlq ymm30, ymm20, 16
	vpaddq ymm7, ymm31, ymm30

 ret
.p2align 6
.globl qh_sqry
qh_sqry:
	vpaddq ymm31, ymm0, ymm0
	vpaddq ymm30, ymm1, ymm1
	vpaddq ymm29, ymm2, ymm2
	vpaddq ymm28, ymm3, ymm3
	vpaddq ymm27, ymm4, ymm4
	vpaddq ymm26, ymm5, ymm5
	vpaddq ymm25, ymm6, ymm6
	vpbroadcastq ymm24, [r10+120]
	vpmadd52huq ymm24, ymm0, ymm0
	vpbroadcastq ymm23, [r10+128]
	vpmadd52huq ymm23, ymm31, ymm1
	vpbroadcastq ymm22, [r10+136]
	vpmadd52huq ymm22, ymm1, ymm1
	vpmadd52huq ymm22, ymm31, ymm2
	vpbroadcastq ymm21, [r10+144]
	vpmadd52huq ymm21, ymm30, ymm2
	vpmadd52huq ymm21, ymm31, ymm3
	vpbroadcastq ymm20, [r10+152]
	vpmadd52huq ymm20, ymm2, ymm2
	vpmadd52huq ymm20, ymm30, ymm3
	vpmadd52huq ymm20, ymm31, ymm4
	vpbroadcastq ymm19, [r10+160]
	vpmadd52huq ymm19, ymm29, ymm3
	vpmadd52huq ymm19, ymm30, ymm4
	vpmadd52huq ymm19, ymm31, ymm5
	vpbroadcastq ymm18, [r10+168]
	vpmadd52huq ymm18, ymm3, ymm3
	vpmadd52huq ymm18, ymm29, ymm4
	vpmadd52huq ymm18, ymm30, ymm5
	vpmadd52huq ymm18, ymm31, ymm6
	vpbroadcastq ymm17, [r10+176]
	vpmadd52huq ymm17, ymm28, ymm4
	vpmadd52huq ymm17, ymm29, ymm5
	vpmadd52huq ymm17, ymm30, ymm6
	vpmadd52huq ymm17, ymm31, ymm7
	vpbroadcastq ymm16, [r10+184]
	vpmadd52huq ymm16, ymm4, ymm4
	vpmadd52huq ymm16, ymm28, ymm5
	vpmadd52huq ymm16, ymm29, ymm6
	vpmadd52huq ymm16, ymm30, ymm7
	vpxorq ymm15, ymm15, ymm15
	vpmadd52huq ymm15, ymm27, ymm5
	vpmadd52huq ymm15, ymm28, ymm6
	vpmadd52huq ymm15, ymm29, ymm7
	vpbroadcastq ymm14, [r10+192]
	vpsubq ymm15, ymm15, ymm14
	vpxorq ymm14, ymm14, ymm14
	vpmadd52huq ymm14, ymm5, ymm5
	vpmadd52huq ymm14, ymm27, ymm6
	vpmadd52huq ymm14, ymm28, ymm7
	vpbroadcastq ymm13, [r10+200]
	vpsubq ymm14, ymm14, ymm13
	vpxorq ymm13, ymm13, ymm13
	vpmadd52huq ymm13, ymm26, ymm6
	vpmadd52huq ymm13, ymm27, ymm7
	vpbroadcastq ymm12, [r10+208]
	vpsubq ymm13, ymm13, ymm12
	vpxorq ymm12, ymm12, ymm12
	vpmadd52huq ymm12, ymm6, ymm6
	vpmadd52huq ymm12, ymm26, ymm7
	vpbroadcastq ymm11, [r10+216]
	vpsubq ymm12, ymm12, ymm11
	vpxorq ymm11, ymm11, ymm11
	vpmadd52huq ymm11, ymm25, ymm7
	vpbroadcastq ymm10, [r10+224]
	vpsubq ymm11, ymm11, ymm10
	vpxorq ymm10, ymm10, ymm10
	vpmadd52huq ymm10, ymm7, ymm7
	vpbroadcastq ymm9, [r10+232]
	vpsubq ymm10, ymm10, ymm9
	vpbroadcastq ymm9, [r10+248]
	vpmadd52luq ymm9, ymm0, ymm0
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm31, ymm1
	vpsllq ymm24, ymm24, 4
	vpaddq ymm24, ymm8, ymm24
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm1, ymm1
	vpmadd52luq ymm8, ymm31, ymm2
	vpsllq ymm23, ymm23, 4
	vpaddq ymm23, ymm8, ymm23
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm30, ymm2
	vpmadd52luq ymm8, ymm31, ymm3
	vpsllq ymm22, ymm22, 4
	vpaddq ymm22, ymm8, ymm22
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm2, ymm2
	vpmadd52luq ymm8, ymm30, ymm3
	vpmadd52luq ymm8, ymm31, ymm4
	vpsllq ymm21, ymm21, 4
	vpaddq ymm21, ymm8, ymm21
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm29, ymm3
	vpmadd52luq ymm8, ymm30, ymm4
	vpmadd52luq ymm8, ymm31, ymm5
	vpsllq ymm20, ymm20, 4
	vpaddq ymm20, ymm8, ymm20
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm3, ymm3
	vpmadd52luq ymm8, ymm29, ymm4
	vpmadd52luq ymm8, ymm30, ymm5
	vpmadd52luq ymm8, ymm31, ymm6
	vpsllq ymm19, ymm19, 4
	vpaddq ymm19, ymm8, ymm19
	vpxorq ymm8, ymm8, ymm8
	vpmadd52luq ymm8, ymm28, ymm4
	vpmadd52luq ymm8, ymm29, ymm5
	vpmadd52luq ymm8, ymm30, ymm6
	vpmadd52luq ymm8, ymm31, ymm7
	vpsllq ymm31, ymm18, 4
	vpaddq ymm31, ymm8, ymm31
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm4, ymm4
	vpmadd52luq ymm18, ymm28, ymm5
	vpmadd52luq ymm18, ymm29, ymm6
	vpmadd52luq ymm18, ymm30, ymm7
	vpsllq ymm30, ymm17, 4
	vpaddq ymm30, ymm18, ymm30
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm27, ymm5
	vpmadd52luq ymm18, ymm28, ymm6
	vpmadd52luq ymm18, ymm29, ymm7
	vpsllq ymm29, ymm16, 4
	vpaddq ymm29, ymm18, ymm29
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm5, ymm5
	vpmadd52luq ymm18, ymm27, ymm6
	vpmadd52luq ymm18, ymm28, ymm7
	vpsllq ymm28, ymm15, 4
	vpaddq ymm28, ymm18, ymm28
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm26, ymm6
	vpmadd52luq ymm18, ymm27, ymm7
	vpsllq ymm27, ymm14, 4
	vpaddq ymm27, ymm18, ymm27
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm6, ymm6
	vpmadd52luq ymm18, ymm26, ymm7
	vpsllq ymm26, ymm13, 4
	vpaddq ymm26, ymm18, ymm26
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm25, ymm7
	vpsllq ymm25, ymm12, 4
	vpaddq ymm25, ymm18, ymm25
	vpxorq ymm18, ymm18, ymm18
	vpmadd52luq ymm18, ymm7, ymm7
	vpsllq ymm17, ymm11, 4
	vpaddq ymm18, ymm18, ymm17
	vpsllq ymm17, ymm10, 4
	vpmadd52luq ymm30, ymm18, QWORD PTR [r10+256]{1to4}
	vpaddq ymm30, ymm30, ymm18
	vpmadd52luq ymm29, ymm17, QWORD PTR [r10+256]{1to4}
	vpaddq ymm29, ymm29, ymm17
	vpsraq ymm16, ymm18, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm29, ymm29, ymm16
	vpsraq ymm16, ymm17, 20
	vpsllq ymm16, ymm16, 4
	vpaddq ymm28, ymm28, ymm16
	vpaddq ymm31, ymm31, ymm17
	vpaddq ymm31, ymm31, ymm25
	vpsraq ymm16, ymm31, 32
	vpsubq ymm17, ymm25, ymm17
	vpaddq ymm17, ymm16, ymm17
	vpsrlq ymm16, ymm17, 16
	vpaddq ymm30, ymm30, ymm16
	vpaddq ymm16, ymm9, ymm30
	vpsraq ymm15, ymm16, 32
	vpsubq ymm15, ymm15, ymm30
	vpaddq ymm24, ymm24, ymm29
	vpsraq ymm14, ymm24, 32
	vpsubq ymm14, ymm14, ymm29
	vpaddq ymm23, ymm23, ymm28
	vpaddq ymm23, ymm23, ymm30
	vpsraq ymm13, ymm23, 32
	vpsubq ymm30, ymm30, ymm28
	vpaddq ymm30, ymm13, ymm30
	vpaddq ymm22, ymm22, ymm27
	vpaddq ymm22, ymm22, ymm29
	vpsraq ymm13, ymm22, 32
	vpsubq ymm29, ymm29, ymm27
	vpaddq ymm29, ymm13, ymm29
	vpaddq ymm21, ymm21, ymm26
	vpaddq ymm21, ymm21, ymm28
	vpsraq ymm13, ymm21, 32
	vpsubq ymm28, ymm28, ymm26
	vpaddq ymm28, ymm13, ymm28
	vpaddq ymm20, ymm20, ymm25
	vpaddq ymm20, ymm20, ymm27
	vpsraq ymm13, ymm20, 32
	vpsubq ymm27, ymm27, ymm25
	vpaddq ymm27, ymm13, ymm27
	vpaddq ymm25, ymm19, ymm18
	vpaddq ymm25, ymm25, ymm26
	vpsraq ymm19, ymm25, 32
	vpsubq ymm26, ymm26, ymm18
	vpaddq ymm26, ymm19, ymm26
	vpbroadcastq ymm19, [r10+264]
	vpandq ymm19, ymm16, ymm19
	vbroadcasti32x4 ymm18, [r10+272]
	vpshufb ymm18, ymm15, ymm18
	vpaddq ymm0, ymm19, ymm18
	vpbroadcastq ymm19, [r10+264]
	vpandq ymm19, ymm24, ymm19
	vbroadcasti32x4 ymm24, [r10+272]
	vpshufb ymm24, ymm14, ymm24
	vpaddq ymm24, ymm19, ymm24
	vpsrlq ymm19, ymm15, 16
	vpaddq ymm1, ymm24, ymm19
	vpbroadcastq ymm24, [r10+264]
	vpandq ymm24, ymm23, ymm24
	vbroadcasti32x4 ymm23, [r10+272]
	vpshufb ymm23, ymm30, ymm23
	vpaddq ymm24, ymm24, ymm23
	vpsrlq ymm23, ymm14, 16
	vpaddq ymm2, ymm24, ymm23
	vpbroadcastq ymm24, [r10+264]
	vpandq ymm24, ymm22, ymm24
	vbroadcasti32x4 ymm23, [r10+272]
	vpshufb ymm23, ymm29, ymm23
	vpaddq ymm24, ymm24, ymm23
	vpsrlq ymm30, ymm30, 16
	vpaddq ymm3, ymm24, ymm30
	vpbroadcastq ymm30, [r10+264]
	vpandq ymm30, ymm21, ymm30
	vbroadcasti32x4 ymm24, [r10+272]
	vpshufb ymm24, ymm28, ymm24
	vpaddq ymm30, ymm30, ymm24
	vpsrlq ymm29, ymm29, 16
	vpaddq ymm4, ymm30, ymm29
	vpbroadcastq ymm30, [r10+264]
	vpandq ymm30, ymm20, ymm30
	vbroadcasti32x4 ymm29, [r10+272]
	vpshufb ymm29, ymm27, ymm29
	vpaddq ymm30, ymm30, ymm29
	vpsrlq ymm29, ymm28, 16
	vpaddq ymm5, ymm30, ymm29
	vpbroadcastq ymm30, [r10+264]
	vpandq ymm30, ymm25, ymm30
	vbroadcasti32x4 ymm29, [r10+272]
	vpshufb ymm29, ymm26, ymm29
	vpaddq ymm30, ymm30, ymm29
	vpsrlq ymm29, ymm27, 16
	vpaddq ymm6, ymm30, ymm29
	vpbroadcastq ymm30, [r10+264]
	vpandq ymm30, ymm31, ymm30
	vbroadcasti32x4 ymm31, [r10+272]
	vpshufb ymm31, ymm17, ymm31
	vpaddq ymm31, ymm30, ymm31
	vpsrlq ymm30, ymm26, 16
	vpaddq ymm7, ymm31, ymm30

 ret
.p2align 6
.globl qh_mulzm
qh_mulzm:
 vmovdqu64 zmm0, [r8+0]
 vmovdqu64 zmm1, [r8+64]
 vmovdqu64 zmm2, [r8+128]
 vmovdqu64 zmm3, [r8+192]
 vmovdqu64 zmm4, [r8+256]
 vmovdqu64 zmm5, [r8+320]
 vmovdqu64 zmm6, [r8+384]
 vmovdqu64 zmm7, [r8+448]
 vmovdqu64 zmm8, [rdx+0]
 vmovdqu64 zmm9, [rdx+64]
 vmovdqu64 zmm10, [rdx+128]
 vmovdqu64 zmm11, [rdx+192]
 vmovdqu64 zmm12, [rdx+256]
 vmovdqu64 zmm13, [rdx+320]
 vmovdqu64 zmm14, [rdx+384]
 vmovdqu64 zmm15, [rdx+448]
 call qh_mulz
 vmovdqu64 [r12+0], zmm0
 vmovdqu64 [r12+64], zmm1
 vmovdqu64 [r12+128], zmm2
 vmovdqu64 [r12+192], zmm3
 vmovdqu64 [r12+256], zmm4
 vmovdqu64 [r12+320], zmm5
 vmovdqu64 [r12+384], zmm6
 vmovdqu64 [r12+448], zmm7
 ret
.p2align 6
.globl qh_sqrzm
qh_sqrzm:
 vmovdqu64 zmm0, [r8+0]
 vmovdqu64 zmm1, [r8+64]
 vmovdqu64 zmm2, [r8+128]
 vmovdqu64 zmm3, [r8+192]
 vmovdqu64 zmm4, [r8+256]
 vmovdqu64 zmm5, [r8+320]
 vmovdqu64 zmm6, [r8+384]
 vmovdqu64 zmm7, [r8+448]
 call qh_sqrz
 vmovdqu64 [r12+0], zmm0
 vmovdqu64 [r12+64], zmm1
 vmovdqu64 [r12+128], zmm2
 vmovdqu64 [r12+192], zmm3
 vmovdqu64 [r12+256], zmm4
 vmovdqu64 [r12+320], zmm5
 vmovdqu64 [r12+384], zmm6
 vmovdqu64 [r12+448], zmm7
 ret
.p2align 6
.globl qh_mulym
qh_mulym:
 vmovdqu64 ymm0, [r8+0]
 vmovdqu64 ymm1, [r8+32]
 vmovdqu64 ymm2, [r8+64]
 vmovdqu64 ymm3, [r8+96]
 vmovdqu64 ymm4, [r8+128]
 vmovdqu64 ymm5, [r8+160]
 vmovdqu64 ymm6, [r8+192]
 vmovdqu64 ymm7, [r8+224]
 vmovdqu64 ymm8, [rdx+0]
 vmovdqu64 ymm9, [rdx+32]
 vmovdqu64 ymm10, [rdx+64]
 vmovdqu64 ymm11, [rdx+96]
 vmovdqu64 ymm12, [rdx+128]
 vmovdqu64 ymm13, [rdx+160]
 vmovdqu64 ymm14, [rdx+192]
 vmovdqu64 ymm15, [rdx+224]
 call qh_muly
 vmovdqu64 [r12+0], ymm0
 vmovdqu64 [r12+32], ymm1
 vmovdqu64 [r12+64], ymm2
 vmovdqu64 [r12+96], ymm3
 vmovdqu64 [r12+128], ymm4
 vmovdqu64 [r12+160], ymm5
 vmovdqu64 [r12+192], ymm6
 vmovdqu64 [r12+224], ymm7
 ret
.p2align 6
.globl qh_sqrym
qh_sqrym:
 vmovdqu64 ymm0, [r8+0]
 vmovdqu64 ymm1, [r8+32]
 vmovdqu64 ymm2, [r8+64]
 vmovdqu64 ymm3, [r8+96]
 vmovdqu64 ymm4, [r8+128]
 vmovdqu64 ymm5, [r8+160]
 vmovdqu64 ymm6, [r8+192]
 vmovdqu64 ymm7, [r8+224]
 call qh_sqry
 vmovdqu64 [r12+0], ymm0
 vmovdqu64 [r12+32], ymm1
 vmovdqu64 [r12+64], ymm2
 vmovdqu64 [r12+96], ymm3
 vmovdqu64 [r12+128], ymm4
 vmovdqu64 [r12+160], ymm5
 vmovdqu64 [r12+192], ymm6
 vmovdqu64 [r12+224], ymm7
 ret
.p2align 6
.globl qh_selx
qh_selx:
 mov eax, 240
 kmovw k7, eax
 vpbroadcastq zmm5, [rbx]
 vpbroadcastq zmm5{k7}, [rbx+24]
 vpsrlvq zmm5, zmm5, [r10+384]
 vpsllq zmm7, zmm5, 43
 vpsraq zmm7, zmm7, 63
 vpternlogq zmm5, zmm7, QWORD PTR [r10+328]{1to8}, 210
 vpsllq zmm16, zmm5, 47
 vpsraq zmm16, zmm16, 63
 vpandq zmm11, zmm5, QWORD PTR [r10+320]{1to8}
 vpsrlq zmm12, zmm11, 3
 vpsrlq zmm13, zmm11, 6
 vpsrlq zmm14, zmm11, 9
 vpternlogq zmm11, zmm12, zmm13, 254
 vporq zmm11, zmm11, zmm14
 vpsllq zmm12, zmm11, 1
 vpsllq zmm13, zmm11, 33
 vpbroadcastq zmm4, [r10+304]
 vpternlogq zmm4, zmm12, zmm13, 224
 vporq zmm4, zmm4, QWORD PTR [r10+312]{1to8}
 vmovdqu64 zmm0, [rdx+0]
 vmovdqu64 zmm2, [rdx+128]
 vmovdqu64 zmm5, [rdx+24576]
 vmovdqu64 zmm7, [rdx+24704]
 vpermt2d zmm0, zmm4, [rdx+64]
 vpermt2d zmm2, zmm4, [rdx+192]
 vpermt2d zmm5, zmm4, [rdx+24640]
 vpermt2d zmm7, zmm4, [rdx+24768]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm20{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+256]
 vmovdqu64 zmm2, [rdx+384]
 vmovdqu64 zmm5, [rdx+24832]
 vmovdqu64 zmm7, [rdx+24960]
 vpermt2d zmm0, zmm4, [rdx+320]
 vpermt2d zmm2, zmm4, [rdx+448]
 vpermt2d zmm5, zmm4, [rdx+24896]
 vpermt2d zmm7, zmm4, [rdx+25024]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm21{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+512]
 vmovdqu64 zmm2, [rdx+640]
 vmovdqu64 zmm5, [rdx+25088]
 vmovdqu64 zmm7, [rdx+25216]
 vpermt2d zmm0, zmm4, [rdx+576]
 vpermt2d zmm2, zmm4, [rdx+704]
 vpermt2d zmm5, zmm4, [rdx+25152]
 vpermt2d zmm7, zmm4, [rdx+25280]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm22{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+768]
 vmovdqu64 zmm2, [rdx+896]
 vmovdqu64 zmm5, [rdx+25344]
 vmovdqu64 zmm7, [rdx+25472]
 vpermt2d zmm0, zmm4, [rdx+832]
 vpermt2d zmm2, zmm4, [rdx+960]
 vpermt2d zmm5, zmm4, [rdx+25408]
 vpermt2d zmm7, zmm4, [rdx+25536]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm23{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+1024]
 vmovdqu64 zmm2, [rdx+1152]
 vmovdqu64 zmm5, [rdx+25600]
 vmovdqu64 zmm7, [rdx+25728]
 vpermt2d zmm0, zmm4, [rdx+1088]
 vpermt2d zmm2, zmm4, [rdx+1216]
 vpermt2d zmm5, zmm4, [rdx+25664]
 vpermt2d zmm7, zmm4, [rdx+25792]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm24{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+1280]
 vmovdqu64 zmm2, [rdx+1408]
 vmovdqu64 zmm5, [rdx+25856]
 vmovdqu64 zmm7, [rdx+25984]
 vpermt2d zmm0, zmm4, [rdx+1344]
 vpermt2d zmm2, zmm4, [rdx+1472]
 vpermt2d zmm5, zmm4, [rdx+25920]
 vpermt2d zmm7, zmm4, [rdx+26048]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm25{k7}, zmm0, zmm5
 vpbroadcastq zmm15, [r10+288]
 vpandq zmm0, zmm20, zmm15
 vpsrlq zmm1, zmm20, 48
 vpsllq zmm27, zmm21, 16
 vpternlogq zmm1, zmm27, zmm15, 248
 vpsrlq zmm2, zmm21, 32
 vpsllq zmm27, zmm22, 32
 vpternlogq zmm2, zmm27, zmm15, 248
 vpsrlq zmm3, zmm22, 16
 vpandq zmm4, zmm23, zmm15
 vpsrlq zmm5, zmm23, 48
 vpsllq zmm27, zmm24, 16
 vpternlogq zmm5, zmm27, zmm15, 248
 vpsrlq zmm6, zmm24, 32
 vpsllq zmm27, zmm25, 32
 vpternlogq zmm6, zmm27, zmm15, 248
 vpsrlq zmm7, zmm25, 16
 ret
.p2align 6
.globl qh_sely
qh_sely:
 mov eax, 240
 kmovw k7, eax
 vpbroadcastq zmm5, [rbx]
 vpbroadcastq zmm5{k7}, [rbx+24]
 vpsrlvq zmm5, zmm5, [r10+384]
 vpsllq zmm7, zmm5, 43
 vpsraq zmm7, zmm7, 63
 vpternlogq zmm5, zmm7, QWORD PTR [r10+328]{1to8}, 210
 vpsllq zmm16, zmm5, 47
 vpsraq zmm16, zmm16, 63
 vmovdqu64 zmm17, [r10+448]
 vpternlogq zmm17, zmm7, zmm7, 195
 vpandq zmm11, zmm5, QWORD PTR [r10+320]{1to8}
 vpsrlq zmm12, zmm11, 3
 vpsrlq zmm13, zmm11, 6
 vpsrlq zmm14, zmm11, 9
 vpternlogq zmm11, zmm12, zmm13, 254
 vporq zmm11, zmm11, zmm14
 vpsllq zmm12, zmm11, 1
 vpsllq zmm13, zmm11, 33
 vpbroadcastq zmm4, [r10+304]
 vpternlogq zmm4, zmm12, zmm13, 224
 vporq zmm4, zmm4, QWORD PTR [r10+312]{1to8}
 vmovdqu64 zmm0, [rdx+1536]
 vmovdqu64 zmm2, [rdx+1664]
 vmovdqu64 zmm5, [rdx+26112]
 vmovdqu64 zmm7, [rdx+26240]
 vpermt2d zmm0, zmm4, [rdx+1600]
 vpermt2d zmm2, zmm4, [rdx+1728]
 vpermt2d zmm5, zmm4, [rdx+26176]
 vpermt2d zmm7, zmm4, [rdx+26304]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm20{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+1792]
 vmovdqu64 zmm2, [rdx+1920]
 vmovdqu64 zmm5, [rdx+26368]
 vmovdqu64 zmm7, [rdx+26496]
 vpermt2d zmm0, zmm4, [rdx+1856]
 vpermt2d zmm2, zmm4, [rdx+1984]
 vpermt2d zmm5, zmm4, [rdx+26432]
 vpermt2d zmm7, zmm4, [rdx+26560]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm21{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+2048]
 vmovdqu64 zmm2, [rdx+2176]
 vmovdqu64 zmm5, [rdx+26624]
 vmovdqu64 zmm7, [rdx+26752]
 vpermt2d zmm0, zmm4, [rdx+2112]
 vpermt2d zmm2, zmm4, [rdx+2240]
 vpermt2d zmm5, zmm4, [rdx+26688]
 vpermt2d zmm7, zmm4, [rdx+26816]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm22{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+2304]
 vmovdqu64 zmm2, [rdx+2432]
 vmovdqu64 zmm5, [rdx+26880]
 vmovdqu64 zmm7, [rdx+27008]
 vpermt2d zmm0, zmm4, [rdx+2368]
 vpermt2d zmm2, zmm4, [rdx+2496]
 vpermt2d zmm5, zmm4, [rdx+26944]
 vpermt2d zmm7, zmm4, [rdx+27072]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm23{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+2560]
 vmovdqu64 zmm2, [rdx+2688]
 vmovdqu64 zmm5, [rdx+27136]
 vmovdqu64 zmm7, [rdx+27264]
 vpermt2d zmm0, zmm4, [rdx+2624]
 vpermt2d zmm2, zmm4, [rdx+2752]
 vpermt2d zmm5, zmm4, [rdx+27200]
 vpermt2d zmm7, zmm4, [rdx+27328]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm24{k7}, zmm0, zmm5
 vmovdqu64 zmm0, [rdx+2816]
 vmovdqu64 zmm2, [rdx+2944]
 vmovdqu64 zmm5, [rdx+27392]
 vmovdqu64 zmm7, [rdx+27520]
 vpermt2d zmm0, zmm4, [rdx+2880]
 vpermt2d zmm2, zmm4, [rdx+3008]
 vpermt2d zmm5, zmm4, [rdx+27456]
 vpermt2d zmm7, zmm4, [rdx+27584]
 vpternlogq zmm0, zmm2, zmm16, 216
 vpternlogq zmm5, zmm7, zmm16, 216
 vpblendmq zmm25{k7}, zmm0, zmm5
 vpbroadcastq zmm15, [r10+288]
 vpandq zmm0, zmm20, zmm15
 vpbroadcastq zmm27, [r10+576]
 vpsubq zmm27, zmm27, zmm0
 vpternlogq zmm0, zmm27, zmm17, 216
 vpsrlq zmm1, zmm20, 48
 vpsllq zmm27, zmm21, 16
 vpternlogq zmm1, zmm27, zmm15, 248
 vpbroadcastq zmm27, [r10+584]
 vpsubq zmm27, zmm27, zmm1
 vpternlogq zmm1, zmm27, zmm17, 216
 vpsrlq zmm2, zmm21, 32
 vpsllq zmm27, zmm22, 32
 vpternlogq zmm2, zmm27, zmm15, 248
 vpbroadcastq zmm27, [r10+592]
 vpsubq zmm27, zmm27, zmm2
 vpternlogq zmm2, zmm27, zmm17, 216
 vpsrlq zmm3, zmm22, 16
 vpbroadcastq zmm27, [r10+600]
 vpsubq zmm27, zmm27, zmm3
 vpternlogq zmm3, zmm27, zmm17, 216
 vpandq zmm4, zmm23, zmm15
 vpbroadcastq zmm27, [r10+608]
 vpsubq zmm27, zmm27, zmm4
 vpternlogq zmm4, zmm27, zmm17, 216
 vpsrlq zmm5, zmm23, 48
 vpsllq zmm27, zmm24, 16
 vpternlogq zmm5, zmm27, zmm15, 248
 vpbroadcastq zmm27, [r10+616]
 vpsubq zmm27, zmm27, zmm5
 vpternlogq zmm5, zmm27, zmm17, 216
 vpsrlq zmm6, zmm24, 32
 vpsllq zmm27, zmm25, 32
 vpternlogq zmm6, zmm27, zmm15, 248
 vpbroadcastq zmm27, [r10+624]
 vpsubq zmm27, zmm27, zmm6
 vpternlogq zmm6, zmm27, zmm17, 216
 vpsrlq zmm7, zmm25, 16
 vpbroadcastq zmm27, [r10+632]
 vpsubq zmm27, zmm27, zmm7
 vpternlogq zmm7, zmm27, zmm17, 216
 ret
.p2align 6
.globl qh_xpair
qh_xpair:
 call qh_selx
 vmovdqu64 [r12+0], zmm0
 vmovdqu64 [r12+64], zmm1
 vmovdqu64 [r12+128], zmm2
 vmovdqu64 [r12+192], zmm3
 vmovdqu64 [r12+256], zmm4
 vmovdqu64 [r12+320], zmm5
 vmovdqu64 [r12+384], zmm6
 vmovdqu64 [r12+448], zmm7
 add rbx, 3
 add rdx, 3072
 call qh_selx
 vmovdqu64 zmm30, [r12+0]
 vpaddq zmm31, zmm30, zmm0
 vpaddq zmm29, zmm0, QWORD PTR [r10+576]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+0], zmm31
 vmovdqu64 [r12+0], zmm29
 vmovdqu64 zmm30, [r12+64]
 vpaddq zmm31, zmm30, zmm1
 vpaddq zmm29, zmm1, QWORD PTR [r10+584]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+64], zmm31
 vmovdqu64 [r12+64], zmm29
 vmovdqu64 zmm30, [r12+128]
 vpaddq zmm31, zmm30, zmm2
 vpaddq zmm29, zmm2, QWORD PTR [r10+592]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+128], zmm31
 vmovdqu64 [r12+128], zmm29
 vmovdqu64 zmm30, [r12+192]
 vpaddq zmm31, zmm30, zmm3
 vpaddq zmm29, zmm3, QWORD PTR [r10+600]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+192], zmm31
 vmovdqu64 [r12+192], zmm29
 vmovdqu64 zmm30, [r12+256]
 vpaddq zmm31, zmm30, zmm4
 vpaddq zmm29, zmm4, QWORD PTR [r10+608]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+256], zmm31
 vmovdqu64 [r12+256], zmm29
 vmovdqu64 zmm30, [r12+320]
 vpaddq zmm31, zmm30, zmm5
 vpaddq zmm29, zmm5, QWORD PTR [r10+616]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+320], zmm31
 vmovdqu64 [r12+320], zmm29
 vmovdqu64 zmm30, [r12+384]
 vpaddq zmm31, zmm30, zmm6
 vpaddq zmm29, zmm6, QWORD PTR [r10+624]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+384], zmm31
 vmovdqu64 [r12+384], zmm29
 vmovdqu64 zmm30, [r12+448]
 vpaddq zmm31, zmm30, zmm7
 vpaddq zmm29, zmm7, QWORD PTR [r10+632]{1to8}
 vpsubq zmm29, zmm29, zmm30
 vmovdqu64 [r8+448], zmm31
 vmovdqu64 [r12+448], zmm29
 ret
.p2align 6
.globl qh_rise
qh_rise:
 call qh_sely
 vmovdqu64 [r12+0], zmm0
 vmovdqu64 [r12+64], zmm1
 vmovdqu64 [r12+128], zmm2
 vmovdqu64 [r12+192], zmm3
 vmovdqu64 [r12+256], zmm4
 vmovdqu64 [r12+320], zmm5
 vmovdqu64 [r12+384], zmm6
 vmovdqu64 [r12+448], zmm7
 add rbx, 3
 add rdx, 3072
 call qh_sely
 vmovdqu64 zmm30, [r12+0]
 vpaddq zmm31, zmm30, zmm0
 vpaddq zmm0, zmm0, QWORD PTR [r10+512]{1to8}
 vpsubq zmm0, zmm0, zmm30
 vmovdqu64 [r12+0], zmm31
 vmovdqu64 zmm30, [r12+64]
 vpaddq zmm31, zmm30, zmm1
 vpaddq zmm1, zmm1, QWORD PTR [r10+520]{1to8}
 vpsubq zmm1, zmm1, zmm30
 vmovdqu64 [r12+64], zmm31
 vmovdqu64 zmm30, [r12+128]
 vpaddq zmm31, zmm30, zmm2
 vpaddq zmm2, zmm2, QWORD PTR [r10+528]{1to8}
 vpsubq zmm2, zmm2, zmm30
 vmovdqu64 [r12+128], zmm31
 vmovdqu64 zmm30, [r12+192]
 vpaddq zmm31, zmm30, zmm3
 vpaddq zmm3, zmm3, QWORD PTR [r10+536]{1to8}
 vpsubq zmm3, zmm3, zmm30
 vmovdqu64 [r12+192], zmm31
 vmovdqu64 zmm30, [r12+256]
 vpaddq zmm31, zmm30, zmm4
 vpaddq zmm4, zmm4, QWORD PTR [r10+544]{1to8}
 vpsubq zmm4, zmm4, zmm30
 vmovdqu64 [r12+256], zmm31
 vmovdqu64 zmm30, [r12+320]
 vpaddq zmm31, zmm30, zmm5
 vpaddq zmm5, zmm5, QWORD PTR [r10+552]{1to8}
 vpsubq zmm5, zmm5, zmm30
 vmovdqu64 [r12+320], zmm31
 vmovdqu64 zmm30, [r12+384]
 vpaddq zmm31, zmm30, zmm6
 vpaddq zmm6, zmm6, QWORD PTR [r10+560]{1to8}
 vpsubq zmm6, zmm6, zmm30
 vmovdqu64 [r12+384], zmm31
 vmovdqu64 zmm30, [r12+448]
 vpaddq zmm31, zmm30, zmm7
 vpaddq zmm7, zmm7, QWORD PTR [r10+568]{1to8}
 vpsubq zmm7, zmm7, zmm30
 vmovdqu64 [r12+448], zmm31
 vmovdqu64 zmm8, [r8+0]
 vmovdqu64 zmm9, [r8+64]
 vmovdqu64 zmm10, [r8+128]
 vmovdqu64 zmm11, [r8+192]
 vmovdqu64 zmm12, [r8+256]
 vmovdqu64 zmm13, [r8+320]
 vmovdqu64 zmm14, [r8+384]
 vmovdqu64 zmm15, [r8+448]
 call qh_mulz
 vmovdqu64 [r8+0], zmm0
 vmovdqu64 [r8+64], zmm1
 vmovdqu64 [r8+128], zmm2
 vmovdqu64 [r8+192], zmm3
 vmovdqu64 [r8+256], zmm4
 vmovdqu64 [r8+320], zmm5
 vmovdqu64 [r8+384], zmm6
 vmovdqu64 [r8+448], zmm7
 ret
.p2align 6
.globl qh_chord
qh_chord:
 vmovdqu64 zmm0, [rcx+0]
 vmovdqu64 zmm1, [rcx+64]
 vmovdqu64 zmm2, [rcx+128]
 vmovdqu64 zmm3, [rcx+192]
 vmovdqu64 zmm4, [rcx+256]
 vmovdqu64 zmm5, [rcx+320]
 vmovdqu64 zmm6, [rcx+384]
 vmovdqu64 zmm7, [rcx+448]
 vmovdqu64 zmm8, [r8+0]
 vmovdqu64 zmm9, [r8+64]
 vmovdqu64 zmm10, [r8+128]
 vmovdqu64 zmm11, [r8+192]
 vmovdqu64 zmm12, [r8+256]
 vmovdqu64 zmm13, [r8+320]
 vmovdqu64 zmm14, [r8+384]
 vmovdqu64 zmm15, [r8+448]
 call qh_mulz
 vmovdqu64 [rcx+0], zmm0
 vmovdqu64 [rcx+64], zmm1
 vmovdqu64 [rcx+128], zmm2
 vmovdqu64 [rcx+192], zmm3
 vmovdqu64 [rcx+256], zmm4
 vmovdqu64 [rcx+320], zmm5
 vmovdqu64 [rcx+384], zmm6
 vmovdqu64 [rcx+448], zmm7
 vmovdqu64 zmm0, [rbx+0]
 vmovdqu64 zmm1, [rbx+64]
 vmovdqu64 zmm2, [rbx+128]
 vmovdqu64 zmm3, [rbx+192]
 vmovdqu64 zmm4, [rbx+256]
 vmovdqu64 zmm5, [rbx+320]
 vmovdqu64 zmm6, [rbx+384]
 vmovdqu64 zmm7, [rbx+448]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdx+0]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdx+0], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdx+64]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdx+64], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdx+128]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdx+128], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdx+192]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdx+192], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdx+256]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdx+256], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdx+320]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdx+320], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdx+384]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdx+384], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdx+448]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdx+448], zmm31
 vmovdqu64 zmm0, [rbx+0]
 vmovdqu64 zmm1, [rbx+64]
 vmovdqu64 zmm2, [rbx+128]
 vmovdqu64 zmm3, [rbx+192]
 vmovdqu64 zmm4, [rbx+256]
 vmovdqu64 zmm5, [rbx+320]
 vmovdqu64 zmm6, [rbx+384]
 vmovdqu64 zmm7, [rbx+448]
 call qh_mulz
 vpaddq zmm31, zmm0, [rcx+0]
 vmovdqu64 [rcx+0], zmm31
 vpaddq zmm31, zmm1, [rcx+64]
 vmovdqu64 [rcx+64], zmm31
 vpaddq zmm31, zmm2, [rcx+128]
 vmovdqu64 [rcx+128], zmm31
 vpaddq zmm31, zmm3, [rcx+192]
 vmovdqu64 [rcx+192], zmm31
 vpaddq zmm31, zmm4, [rcx+256]
 vmovdqu64 [rcx+256], zmm31
 vpaddq zmm31, zmm5, [rcx+320]
 vmovdqu64 [rcx+320], zmm31
 vpaddq zmm31, zmm6, [rcx+384]
 vmovdqu64 [rcx+384], zmm31
 vpaddq zmm31, zmm7, [rcx+448]
 vmovdqu64 [rcx+448], zmm31
 ret
.p2align 6
.globl qh_mul_base
qh_mul_base:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	movq rsi, xmm10
	movabs rax, -8536024116973704378
	mov QWORD PTR [rdi+1696], rax
	movabs rax, 6049171194801269826
	mov QWORD PTR [rdi+1704], rax
	movabs rax, 2039665808462080272
	mov QWORD PTR [rdi+1712], rax
	xor eax, eax
	mov QWORD PTR [rdi+1720], rax
	mov QWORD PTR [rdi+1728], rax
	mov QWORD PTR [rdi+1736], rax
	mov QWORD PTR [rdi+1744], rax
	mov r8, QWORD PTR [rdi+1696]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+1696], r8
	mov r8, QWORD PTR [rdi+1704]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+1704], r8
	mov r8, QWORD PTR [rdi+1712]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+1712], r8
	mov r8, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+1720], r8
	mov r8, QWORD PTR [rdi+1728]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+1728], r8
	mov r8, QWORD PTR [rdi+1736]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+1736], r8
	mov r8, QWORD PTR [rdi+1744]
	adc r8, 0
	mov QWORD PTR [rdi+1744], r8
 lea r10, [rip+qh_K]
 lea r9, [rip+VG_P384_HCOMB64]
 lea r11, [rdi+1696]
 lea rbx, [r11+0]
 lea rdx, [r9+0]
 lea r12, [rdi+2240]
 lea r8, [rdi+2752]
 call qh_xpair
 lea rbx, [r11+6]
 lea rdx, [r9+6144]
 lea r12, [rdi+3264]
 lea r8, [rdi+3776]
 call qh_xpair
 lea rbx, [r11+12]
 lea rdx, [r9+12288]
 lea r12, [rdi+4288]
 lea r8, [rdi+4800]
 call qh_xpair
 lea rbx, [r11+18]
 lea rdx, [r9+18432]
 lea r12, [rdi+5312]
 lea r8, [rdi+5824]
 call qh_xpair
 lea r8, [rdi+3264]
 lea rdx, [rdi+2240]
 lea r12, [rdi+6336]
 call qh_mulzm
 lea r8, [rdi+4288]
 lea rdx, [rdi+6336]
 lea r12, [rdi+6848]
 call qh_mulzm
 lea r8, [rdi+5312]
 lea rdx, [rdi+6336]
 lea r12, [rdi+6336]
 call qh_mulzm
 lea r8, [rdi+4288]
 lea rdx, [rdi+5312]
 lea r12, [rdi+4288]
 call qh_mulzm
 lea r8, [rdi+6848]
 lea rdx, [rdi+5312]
 lea r12, [rdi+5312]
 call qh_mulzm
 lea r8, [rdi+4288]
 lea rdx, [rdi+2240]
 lea r12, [rdi+2240]
 call qh_mulzm
 lea r8, [rdi+4288]
 lea rdx, [rdi+3264]
 lea r12, [rdi+4288]
 call qh_mulzm
 lea r8, [rdi+5312]
 lea r12, [rdi+3264]
 call qh_sqrzm
 lea r8, [rdi+2752]
 lea rdx, [rdi+3264]
 lea r12, [rdi+2752]
 call qh_mulzm
 lea r8, [rdi+3776]
 lea rdx, [rdi+3264]
 lea r12, [rdi+3776]
 call qh_mulzm
 lea r8, [rdi+4800]
 lea rdx, [rdi+3264]
 lea r12, [rdi+4800]
 call qh_mulzm
 lea r8, [rdi+5824]
 lea rdx, [rdi+3264]
 lea r12, [rdi+5824]
 call qh_mulzm
 lea r8, [rdi+3264]
 lea rdx, [rdi+5312]
 lea r12, [rdi+3264]
 call qh_mulzm
 lea rbx, [r11+0]
 lea rdx, [r9+0]
 lea r12, [rdi+7360]
 lea r8, [rdi+4288]
 call qh_rise
 lea rbx, [r11+6]
 lea rdx, [r9+6144]
 lea r12, [rdi+7872]
 lea r8, [rdi+2240]
 call qh_rise
 lea rbx, [r11+12]
 lea rdx, [r9+12288]
 lea r12, [rdi+8384]
 lea r8, [rdi+6336]
 call qh_rise
 lea rbx, [r11+18]
 lea rdx, [r9+18432]
 lea r12, [rdi+8896]
 lea r8, [rdi+6848]
 call qh_rise
 lea r8, [rdi+7360]
 lea rdx, [rdi+3264]
 lea r12, [rdi+7360]
 call qh_mulzm
 lea r8, [rdi+7872]
 lea rdx, [rdi+3264]
 lea r12, [rdi+7872]
 call qh_mulzm
 lea r8, [rdi+8384]
 lea rdx, [rdi+3264]
 lea r12, [rdi+8384]
 call qh_mulzm
 lea r8, [rdi+8896]
 lea rdx, [rdi+3264]
 lea r12, [rdi+3264]
 call qh_mulzm
 vmovdqu64 zmm0, [rdi+4288]
 vmovdqu64 zmm1, [rdi+4352]
 vmovdqu64 zmm2, [rdi+4416]
 vmovdqu64 zmm3, [rdi+4480]
 vmovdqu64 zmm4, [rdi+4544]
 vmovdqu64 zmm5, [rdi+4608]
 vmovdqu64 zmm6, [rdi+4672]
 vmovdqu64 zmm7, [rdi+4736]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdi+2752]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdi+2752], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdi+2816]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdi+2816], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdi+2880]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdi+2880], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdi+2944]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdi+2944], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdi+3008]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdi+3008], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdi+3072]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdi+3072], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdi+3136]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdi+3136], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdi+3200]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdi+3200], zmm31
 vmovdqu64 zmm0, [rdi+4288]
 vmovdqu64 zmm1, [rdi+4352]
 vmovdqu64 zmm2, [rdi+4416]
 vmovdqu64 zmm3, [rdi+4480]
 vmovdqu64 zmm4, [rdi+4544]
 vmovdqu64 zmm5, [rdi+4608]
 vmovdqu64 zmm6, [rdi+4672]
 vmovdqu64 zmm7, [rdi+4736]
 call qh_mulz
 vpaddq zmm31, zmm0, [rdi+7360]
 vmovdqu64 [rdi+7360], zmm31
 vpaddq zmm31, zmm1, [rdi+7424]
 vmovdqu64 [rdi+7424], zmm31
 vpaddq zmm31, zmm2, [rdi+7488]
 vmovdqu64 [rdi+7488], zmm31
 vpaddq zmm31, zmm3, [rdi+7552]
 vmovdqu64 [rdi+7552], zmm31
 vpaddq zmm31, zmm4, [rdi+7616]
 vmovdqu64 [rdi+7616], zmm31
 vpaddq zmm31, zmm5, [rdi+7680]
 vmovdqu64 [rdi+7680], zmm31
 vpaddq zmm31, zmm6, [rdi+7744]
 vmovdqu64 [rdi+7744], zmm31
 vpaddq zmm31, zmm7, [rdi+7808]
 vmovdqu64 [rdi+7808], zmm31
 vmovdqu64 zmm0, [rdi+2240]
 vmovdqu64 zmm1, [rdi+2304]
 vmovdqu64 zmm2, [rdi+2368]
 vmovdqu64 zmm3, [rdi+2432]
 vmovdqu64 zmm4, [rdi+2496]
 vmovdqu64 zmm5, [rdi+2560]
 vmovdqu64 zmm6, [rdi+2624]
 vmovdqu64 zmm7, [rdi+2688]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdi+3776]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdi+3776], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdi+3840]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdi+3840], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdi+3904]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdi+3904], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdi+3968]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdi+3968], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdi+4032]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdi+4032], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdi+4096]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdi+4096], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdi+4160]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdi+4160], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdi+4224]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdi+4224], zmm31
 vmovdqu64 zmm0, [rdi+2240]
 vmovdqu64 zmm1, [rdi+2304]
 vmovdqu64 zmm2, [rdi+2368]
 vmovdqu64 zmm3, [rdi+2432]
 vmovdqu64 zmm4, [rdi+2496]
 vmovdqu64 zmm5, [rdi+2560]
 vmovdqu64 zmm6, [rdi+2624]
 vmovdqu64 zmm7, [rdi+2688]
 call qh_mulz
 vpaddq zmm31, zmm0, [rdi+7872]
 vmovdqu64 [rdi+7872], zmm31
 vpaddq zmm31, zmm1, [rdi+7936]
 vmovdqu64 [rdi+7936], zmm31
 vpaddq zmm31, zmm2, [rdi+8000]
 vmovdqu64 [rdi+8000], zmm31
 vpaddq zmm31, zmm3, [rdi+8064]
 vmovdqu64 [rdi+8064], zmm31
 vpaddq zmm31, zmm4, [rdi+8128]
 vmovdqu64 [rdi+8128], zmm31
 vpaddq zmm31, zmm5, [rdi+8192]
 vmovdqu64 [rdi+8192], zmm31
 vpaddq zmm31, zmm6, [rdi+8256]
 vmovdqu64 [rdi+8256], zmm31
 vpaddq zmm31, zmm7, [rdi+8320]
 vmovdqu64 [rdi+8320], zmm31
 vmovdqu64 zmm0, [rdi+6336]
 vmovdqu64 zmm1, [rdi+6400]
 vmovdqu64 zmm2, [rdi+6464]
 vmovdqu64 zmm3, [rdi+6528]
 vmovdqu64 zmm4, [rdi+6592]
 vmovdqu64 zmm5, [rdi+6656]
 vmovdqu64 zmm6, [rdi+6720]
 vmovdqu64 zmm7, [rdi+6784]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdi+4800]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdi+4800], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdi+4864]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdi+4864], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdi+4928]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdi+4928], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdi+4992]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdi+4992], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdi+5056]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdi+5056], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdi+5120]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdi+5120], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdi+5184]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdi+5184], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdi+5248]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdi+5248], zmm31
 vmovdqu64 zmm0, [rdi+6336]
 vmovdqu64 zmm1, [rdi+6400]
 vmovdqu64 zmm2, [rdi+6464]
 vmovdqu64 zmm3, [rdi+6528]
 vmovdqu64 zmm4, [rdi+6592]
 vmovdqu64 zmm5, [rdi+6656]
 vmovdqu64 zmm6, [rdi+6720]
 vmovdqu64 zmm7, [rdi+6784]
 call qh_mulz
 vpaddq zmm31, zmm0, [rdi+8384]
 vmovdqu64 [rdi+8384], zmm31
 vpaddq zmm31, zmm1, [rdi+8448]
 vmovdqu64 [rdi+8448], zmm31
 vpaddq zmm31, zmm2, [rdi+8512]
 vmovdqu64 [rdi+8512], zmm31
 vpaddq zmm31, zmm3, [rdi+8576]
 vmovdqu64 [rdi+8576], zmm31
 vpaddq zmm31, zmm4, [rdi+8640]
 vmovdqu64 [rdi+8640], zmm31
 vpaddq zmm31, zmm5, [rdi+8704]
 vmovdqu64 [rdi+8704], zmm31
 vpaddq zmm31, zmm6, [rdi+8768]
 vmovdqu64 [rdi+8768], zmm31
 vpaddq zmm31, zmm7, [rdi+8832]
 vmovdqu64 [rdi+8832], zmm31
 vmovdqu64 zmm0, [rdi+6848]
 vmovdqu64 zmm1, [rdi+6912]
 vmovdqu64 zmm2, [rdi+6976]
 vmovdqu64 zmm3, [rdi+7040]
 vmovdqu64 zmm4, [rdi+7104]
 vmovdqu64 zmm5, [rdi+7168]
 vmovdqu64 zmm6, [rdi+7232]
 vmovdqu64 zmm7, [rdi+7296]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdi+5824]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdi+5824], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdi+5888]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdi+5888], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdi+5952]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdi+5952], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdi+6016]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdi+6016], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdi+6080]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdi+6080], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdi+6144]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdi+6144], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdi+6208]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdi+6208], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdi+6272]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdi+6272], zmm31
 vmovdqu64 zmm0, [rdi+6848]
 vmovdqu64 zmm1, [rdi+6912]
 vmovdqu64 zmm2, [rdi+6976]
 vmovdqu64 zmm3, [rdi+7040]
 vmovdqu64 zmm4, [rdi+7104]
 vmovdqu64 zmm5, [rdi+7168]
 vmovdqu64 zmm6, [rdi+7232]
 vmovdqu64 zmm7, [rdi+7296]
 call qh_mulz
 vpaddq zmm31, zmm0, [rdi+3264]
 vmovdqu64 [rdi+3264], zmm31
 vpaddq zmm31, zmm1, [rdi+3328]
 vmovdqu64 [rdi+3328], zmm31
 vpaddq zmm31, zmm2, [rdi+3392]
 vmovdqu64 [rdi+3392], zmm31
 vpaddq zmm31, zmm3, [rdi+3456]
 vmovdqu64 [rdi+3456], zmm31
 vpaddq zmm31, zmm4, [rdi+3520]
 vmovdqu64 [rdi+3520], zmm31
 vpaddq zmm31, zmm5, [rdi+3584]
 vmovdqu64 [rdi+3584], zmm31
 vpaddq zmm31, zmm6, [rdi+3648]
 vmovdqu64 [rdi+3648], zmm31
 vpaddq zmm31, zmm7, [rdi+3712]
 vmovdqu64 [rdi+3712], zmm31
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+2752]
 vmovdqu64 zmm29, [rdi+rax*8+3776]
 vpaddq zmm31, zmm30, zmm29
 vpaddq zmm28, zmm29, QWORD PTR [r10+rax+704]{1to8}
 vpsubq zmm28, zmm28, zmm30
 vmovdqu64 [rdi+rax*8+3776], zmm31
 vmovdqu64 [rdi+rax*8+2752], zmm28
 add eax, 8
 cmp eax, 64
 jne 40b
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+4800]
 vmovdqu64 zmm29, [rdi+rax*8+5824]
 vpaddq zmm31, zmm30, zmm29
 vpaddq zmm28, zmm29, QWORD PTR [r10+rax+704]{1to8}
 vpsubq zmm28, zmm28, zmm30
 vmovdqu64 [rdi+rax*8+5824], zmm31
 vmovdqu64 [rdi+rax*8+4800], zmm28
 add eax, 8
 cmp eax, 64
 jne 40b
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+7360]
 vmovdqu64 zmm29, [rdi+rax*8+7872]
 vpaddq zmm31, zmm30, zmm29
 vpaddq zmm28, zmm29, QWORD PTR [r10+rax+768]{1to8}
 vpsubq zmm28, zmm28, zmm30
 vmovdqu64 [rdi+rax*8+7872], zmm31
 vmovdqu64 [rdi+rax*8+7360], zmm28
 add eax, 8
 cmp eax, 64
 jne 40b
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+8384]
 vmovdqu64 zmm29, [rdi+rax*8+3264]
 vpaddq zmm31, zmm30, zmm29
 vpaddq zmm28, zmm29, QWORD PTR [r10+rax+768]{1to8}
 vpsubq zmm28, zmm28, zmm30
 vmovdqu64 [rdi+rax*8+3264], zmm31
 vmovdqu64 [rdi+rax*8+8384], zmm28
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+4800]
 lea rdx, [rdi+2752]
 lea r12, [rdi+6848]
 call qh_mulzm
 lea r8, [rdi+7360]
 lea rdx, [rdi+4800]
 lea r12, [rdi+4800]
 call qh_mulzm
 lea r8, [rdi+8384]
 lea rdx, [rdi+2752]
 lea r12, [rdi+2752]
 call qh_mulzm
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+6848]
 vpsllq zmm29, zmm30, 1
 vmovdqu64 [rdi+rax*8+8384], zmm29
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5312]
 lea rdx, [rdi+8384]
 lea r12, [rdi+8384]
 call qh_mulzm
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+6848]
 vpsllq zmm29, zmm30, 1
 vmovdqu64 [rdi+rax*8+5312], zmm29
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5312]
 lea r12, [rdi+5312]
 call qh_sqrzm
 lea r8, [rdi+3776]
 lea rdx, [rdi+5312]
 lea r12, [rdi+3776]
 call qh_mulzm
 lea r8, [rdi+5312]
 lea rdx, [rdi+6848]
 lea r12, [rdi+6848]
 call qh_mulzm
 lea r8, [rdi+5824]
 lea rdx, [rdi+5312]
 lea r12, [rdi+5312]
 call qh_mulzm
 lea r8, [rdi+7872]
 lea rdx, [rdi+6848]
 lea r12, [rdi+7872]
 call qh_mulzm
 lea r8, [rdi+3264]
 lea rdx, [rdi+6848]
 lea r12, [rdi+6848]
 call qh_mulzm
 vmovdqu64 zmm0, [rdi+4800]
 vmovdqu64 zmm1, [rdi+4864]
 vmovdqu64 zmm2, [rdi+4928]
 vmovdqu64 zmm3, [rdi+4992]
 vmovdqu64 zmm4, [rdi+5056]
 vmovdqu64 zmm5, [rdi+5120]
 vmovdqu64 zmm6, [rdi+5184]
 vmovdqu64 zmm7, [rdi+5248]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdi+3776]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdi+3776], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdi+3840]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdi+3840], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdi+3904]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdi+3904], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdi+3968]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdi+3968], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdi+4032]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdi+4032], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdi+4096]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdi+4096], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdi+4160]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdi+4160], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdi+4224]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdi+4224], zmm31
 vmovdqu64 zmm0, [rdi+4800]
 vmovdqu64 zmm1, [rdi+4864]
 vmovdqu64 zmm2, [rdi+4928]
 vmovdqu64 zmm3, [rdi+4992]
 vmovdqu64 zmm4, [rdi+5056]
 vmovdqu64 zmm5, [rdi+5120]
 vmovdqu64 zmm6, [rdi+5184]
 vmovdqu64 zmm7, [rdi+5248]
 call qh_mulz
 vpaddq zmm31, zmm0, [rdi+7872]
 vmovdqu64 [rdi+7872], zmm31
 vpaddq zmm31, zmm1, [rdi+7936]
 vmovdqu64 [rdi+7936], zmm31
 vpaddq zmm31, zmm2, [rdi+8000]
 vmovdqu64 [rdi+8000], zmm31
 vpaddq zmm31, zmm3, [rdi+8064]
 vmovdqu64 [rdi+8064], zmm31
 vpaddq zmm31, zmm4, [rdi+8128]
 vmovdqu64 [rdi+8128], zmm31
 vpaddq zmm31, zmm5, [rdi+8192]
 vmovdqu64 [rdi+8192], zmm31
 vpaddq zmm31, zmm6, [rdi+8256]
 vmovdqu64 [rdi+8256], zmm31
 vpaddq zmm31, zmm7, [rdi+8320]
 vmovdqu64 [rdi+8320], zmm31
 vmovdqu64 zmm0, [rdi+2752]
 vmovdqu64 zmm1, [rdi+2816]
 vmovdqu64 zmm2, [rdi+2880]
 vmovdqu64 zmm3, [rdi+2944]
 vmovdqu64 zmm4, [rdi+3008]
 vmovdqu64 zmm5, [rdi+3072]
 vmovdqu64 zmm6, [rdi+3136]
 vmovdqu64 zmm7, [rdi+3200]
 call qh_sqrz
 vpaddq zmm31, zmm0, QWORD PTR [r10+512]{1to8}
 vmovdqu64 zmm30, [rdi+5312]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm0, 1
 vpaddq zmm8, zmm29, QWORD PTR [r10+640]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm8, zmm8, zmm28
 vmovdqu64 [rdi+5312], zmm31
 vpaddq zmm31, zmm1, QWORD PTR [r10+520]{1to8}
 vmovdqu64 zmm30, [rdi+5376]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm1, 1
 vpaddq zmm9, zmm29, QWORD PTR [r10+648]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm9, zmm9, zmm28
 vmovdqu64 [rdi+5376], zmm31
 vpaddq zmm31, zmm2, QWORD PTR [r10+528]{1to8}
 vmovdqu64 zmm30, [rdi+5440]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm2, 1
 vpaddq zmm10, zmm29, QWORD PTR [r10+656]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm10, zmm10, zmm28
 vmovdqu64 [rdi+5440], zmm31
 vpaddq zmm31, zmm3, QWORD PTR [r10+536]{1to8}
 vmovdqu64 zmm30, [rdi+5504]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm3, 1
 vpaddq zmm11, zmm29, QWORD PTR [r10+664]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm11, zmm11, zmm28
 vmovdqu64 [rdi+5504], zmm31
 vpaddq zmm31, zmm4, QWORD PTR [r10+544]{1to8}
 vmovdqu64 zmm30, [rdi+5568]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm4, 1
 vpaddq zmm12, zmm29, QWORD PTR [r10+672]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm12, zmm12, zmm28
 vmovdqu64 [rdi+5568], zmm31
 vpaddq zmm31, zmm5, QWORD PTR [r10+552]{1to8}
 vmovdqu64 zmm30, [rdi+5632]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm5, 1
 vpaddq zmm13, zmm29, QWORD PTR [r10+680]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm13, zmm13, zmm28
 vmovdqu64 [rdi+5632], zmm31
 vpaddq zmm31, zmm6, QWORD PTR [r10+560]{1to8}
 vmovdqu64 zmm30, [rdi+5696]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm6, 1
 vpaddq zmm14, zmm29, QWORD PTR [r10+688]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm14, zmm14, zmm28
 vmovdqu64 [rdi+5696], zmm31
 vpaddq zmm31, zmm7, QWORD PTR [r10+568]{1to8}
 vmovdqu64 zmm30, [rdi+5760]
 vpsubq zmm31, zmm31, zmm30
 vpsllq zmm29, zmm7, 1
 vpaddq zmm15, zmm29, QWORD PTR [r10+696]{1to8}
 vpaddq zmm28, zmm30, zmm30
 vpaddq zmm28, zmm28, zmm30
 vpsubq zmm15, zmm15, zmm28
 vmovdqu64 [rdi+5760], zmm31
 vmovdqu64 zmm0, [rdi+2752]
 vmovdqu64 zmm1, [rdi+2816]
 vmovdqu64 zmm2, [rdi+2880]
 vmovdqu64 zmm3, [rdi+2944]
 vmovdqu64 zmm4, [rdi+3008]
 vmovdqu64 zmm5, [rdi+3072]
 vmovdqu64 zmm6, [rdi+3136]
 vmovdqu64 zmm7, [rdi+3200]
 call qh_mulz
 vpaddq zmm31, zmm0, [rdi+6848]
 vmovdqu64 [rdi+6848], zmm31
 vpaddq zmm31, zmm1, [rdi+6912]
 vmovdqu64 [rdi+6912], zmm31
 vpaddq zmm31, zmm2, [rdi+6976]
 vmovdqu64 [rdi+6976], zmm31
 vpaddq zmm31, zmm3, [rdi+7040]
 vmovdqu64 [rdi+7040], zmm31
 vpaddq zmm31, zmm4, [rdi+7104]
 vmovdqu64 [rdi+7104], zmm31
 vpaddq zmm31, zmm5, [rdi+7168]
 vmovdqu64 [rdi+7168], zmm31
 vpaddq zmm31, zmm6, [rdi+7232]
 vmovdqu64 [rdi+7232], zmm31
 vpaddq zmm31, zmm7, [rdi+7296]
 vmovdqu64 [rdi+7296], zmm31
 xor eax, eax
40:
 vmovdqu64 zmm31, [rdi+rax*8+5312]
 vpaddq zmm31, zmm31, QWORD PTR [r10+rax+704]{1to8}
 vpsubq zmm31, zmm31, [rdi+rax*8+3776]
 vmovdqu64 [rdi+rax*8+2752], zmm31
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+8384]
 lea r12, [rdi+2752]
 call qh_mulzm
 xor eax, eax
40:
 vpermq zmm30, [rdi+rax*8+2752], 177
 vmovdqu64 [rdi+rax*8+8384], zmm30
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+8384]
 lea r12, [rdi+8384]
 call qh_mulzm
 xor eax, eax
40:
 vpermq zmm30, [rdi+rax*8+8384], 78
 vmovdqu64 [rdi+rax*8+4800], zmm30
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+8384]
 lea rdx, [rdi+4800]
 lea r12, [rdi+4800]
 call qh_mulzm
 xor eax, eax
40:
 vpermq zmm30, [rdi+rax*8+2752], 177
 vpermq zmm28, [rdi+rax*8+8384], 78
 vmovdqu64 [rdi+rax*8+3264], zmm30
 vmovdqu64 [rdi+rax*8+5824], zmm28
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+3264]
 lea rdx, [rdi+5824]
 lea r12, [rdi+5824]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+832]
 xor eax, eax
40:
 vpermq zmm29, zmm31, [rdi+rax*8+4800]
 vmovdqu64 [rdi+rax*8+3264], zmm29
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+3264]
 lea r12, [rdi+3264]
 call qh_mulzm
 lea r8, [rdi+2752]
 lea rdx, [rdi+3264]
 lea r12, [rdi+2752]
 call qh_mulzm
 xor eax, eax
40:
 vmovdqu64 zmm31, [rdi+rax*8+5312]
 vpaddq zmm31, zmm31, QWORD PTR [r10+rax+704]{1to8}
 vpsubq zmm31, zmm31, [rdi+rax*8+3776]
 vmovdqu64 [rdi+rax*8+4800], zmm31
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+4800]
 lea rdx, [rdi+3264]
 lea r12, [rdi+4800]
 call qh_mulzm
 xor eax, eax
40:
 vmovdqu64 zmm31, [rdi+rax*8+6848]
 vpaddq zmm31, zmm31, QWORD PTR [r10+rax+768]{1to8}
 vpsubq zmm31, zmm31, [rdi+rax*8+7872]
 vmovdqu64 [rdi+rax*8+5824], zmm31
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+3264]
 lea r12, [rdi+5824]
 call qh_mulzm
 xor eax, eax
40:
 vmovdqu64 zmm30, [rdi+rax*8+4800]
 vpsllq zmm29, zmm30, 1
 vmovdqu64 [rdi+rax*8+3264], zmm29
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+3264]
 lea r12, [rdi+3264]
 call qh_sqrzm
 xor eax, eax
40:
 vmovdqu64 zmm31, [rdi+rax*8+3776]
 vpaddq zmm31, zmm31, [rdi+rax*8+5312]
 vmovdqu64 [rdi+rax*8+8384], zmm31
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+8384]
 lea rdx, [rdi+3264]
 lea r12, [rdi+8384]
 call qh_mulzm
 lea r8, [rdi+3264]
 lea rdx, [rdi+4800]
 lea r12, [rdi+4800]
 call qh_mulzm
 xor eax, eax
40:
 vmovdqu64 zmm31, [rdi+rax*8+7872]
 vpaddq zmm31, zmm31, [rdi+rax*8+6848]
 vmovdqu64 [rdi+rax*8+6848], zmm31
 add eax, 8
 cmp eax, 64
 jne 40b
 lea rbx, [rdi+5824]
 lea rdx, [rdi+8384]
 lea rcx, [rdi+6848]
 lea r8, [rdi+4800]
 call qh_chord
 vmovdqu64 zmm31, [r10+896]
 vmovdqu64 zmm30, [r10+960]
 vmovdqu64 zmm29, [r10+1024]
 vmovdqu64 zmm28, [r10+1088]
 mov eax, 3
 kmovw k1, eax
 mov eax, 12
 kmovw k2, eax
 xor eax, eax
40:
 vpermq zmm26, zmm31, [rdi+rax*8+8384]
 vmovdqu64 zmm27{k1}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+rax+704]{1to8}
 vpermq zmm25, zmm29, [rdi+rax*8+6848]
 vpaddq zmm27{k2}, zmm27, zmm25
 vpermq zmm24, zmm30, [rdi+rax*8+8384]
 vpsubq zmm27{k1}, zmm27, zmm24
 vpermq zmm23, zmm28, [rdi+rax*8+6848]
 vpsubq zmm27{k2}, zmm27, zmm23
 vmovdqu64 [rdi+rax*8+4800], zmm27
 add eax, 8
 cmp eax, 64
 jne 40b
 vmovdqu64 zmm31, [r10+1152]
 vmovdqu64 zmm30, [r10+1216]
 xor eax, eax
40:
 vpermq zmm28, zmm31, [rdi+rax*8+4800]
 vpermq zmm26, zmm30, [rdi+rax*8+4800]
 vmovdqu64 [rdi+rax*8+5824], zmm28
 vmovdqu64 [rdi+rax*8+7872], zmm26
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+7872]
 lea r12, [rdi+7872]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+1280]
 mov eax, 6
 kmovw k3, eax
 mov eax, 8
 kmovw k4, eax
 mov eax, 1
 kmovw k5, eax
 mov eax, 9
 kmovw k6, eax
 xor eax, eax
40:
 vmovdqu64 zmm29, [rdi+rax*8+7872]
 vmovdqu64 zmm30{k3}{z}, zmm29
 vpermq zmm28, zmm31, [rdi+rax*8+2752]
 vpaddq zmm30{k4}, zmm30, zmm28
 vmovdqu64 zmm27, [rdi+rax*8+7872]
 vpsllq zmm26, zmm27, 1
 vpaddq zmm30{k5}, zmm30, zmm26
 vmovdqu64 zmm25{k3}{z}, zmm29
 vpermq zmm24, zmm31, [rdi+rax*8+7872]
 vpsllq zmm23, zmm24, 1
 vpaddq zmm25{k6}, zmm25, zmm23
 vmovdqu64 [rdi+rax*8+5824], zmm30
 vmovdqu64 [rdi+rax*8+4800], zmm25
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+4800]
 lea r12, [rdi+4800]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+1344]
 vmovdqu64 zmm30, [r10+1408]
 vmovdqu64 zmm29, [r10+1472]
 mov eax, 126
 kmovw k7, eax
 xor eax, eax
40:
 vmovdqu64 zmm28{k5}{z}, [rdi+rax*8+7872]
 vpermq zmm27, zmm31, [rdi+rax*8+8384]
 vpaddq zmm28{k7}, zmm28, zmm27
 vpermq zmm26, zmm30, [rdi+rax*8+8384]
 vpaddq zmm28{k3}, zmm28, zmm26
 vpermq zmm24, zmm29, [rdi+rax*8+4800]
 vmovdqu64 [rdi+rax*8+5824], zmm28
 vmovdqu64 [rdi+rax*8+2752], zmm24
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+2752]
 lea r12, [rdi+2752]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+1536]
 vmovdqu64 zmm30, [r10+896]
 vmovdqu64 zmm29, [r10+1600]
 vmovdqu64 zmm28, [r10+1664]
 vmovdqu64 zmm27, [r10+1728]
 mov eax, 243
 kmovw k1, eax
 mov eax, 3
 kmovw k2, eax
 mov eax, 12
 kmovw k4, eax
 mov eax, 240
 kmovw k6, eax
 xor eax, eax
40:
 vpermq zmm25, zmm31, [rdi+rax*8+6848]
 vmovdqu64 zmm26{k1}{z}, zmm25
 vpermq zmm24, zmm30, [rdi+rax*8+6848]
 vpaddq zmm26{k2}, zmm26, zmm24
 vpermq zmm23, zmm29, [rdi+rax*8+7872]
 vpaddq zmm26{k4}, zmm26, zmm23
 vpermq zmm21, zmm28, [rdi+rax*8+2752]
 vmovdqu64 zmm22{k2}{z}, zmm21
 vpaddq zmm22, zmm22, QWORD PTR [r10+rax+640]{1to8}
 vpermq zmm20, zmm29, [rdi+rax*8+4800]
 vpsllq zmm19, zmm20, 1
 vpaddq zmm22{k4}, zmm22, zmm19
 vpermq zmm18, zmm29, [rdi+rax*8+2752]
 vpaddq zmm17, zmm18, zmm18
 vpaddq zmm17, zmm17, zmm18
 vpsubq zmm22{k4}, zmm22, zmm17
 vpermq zmm16, zmm27, [rdi+rax*8+2752]
 vpsllq zmm15, zmm16, 1
 vpaddq zmm22{k6}, zmm22, zmm15
 vmovdqu64 [rdi+rax*8+5824], zmm26
 vmovdqu64 [rdi+rax*8+8384], zmm22
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+8384]
 lea r12, [rdi+8384]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+1792]
 vmovdqu64 zmm30, [r10+1856]
 vmovdqu64 zmm29, [r10+1920]
 vmovdqu64 zmm28, [r10+1984]
 mov eax, 15
 kmovw k5, eax
 vpermq zmm26, zmm31, [rdi+2752]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+768]{1to8}
 vpermq zmm25, zmm30, [rdi+2752]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm0
 vpermq zmm24, zmm30, [rdi+4800]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm0
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm0
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+5824], zmm27
 vpermq zmm26, zmm31, [rdi+2816]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+776]{1to8}
 vpermq zmm25, zmm30, [rdi+2816]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm1
 vpermq zmm24, zmm30, [rdi+4864]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm1
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm1
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+5888], zmm27
 vpermq zmm26, zmm31, [rdi+2880]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+784]{1to8}
 vpermq zmm25, zmm30, [rdi+2880]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm2
 vpermq zmm24, zmm30, [rdi+4928]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm2
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm2
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+5952], zmm27
 vpermq zmm26, zmm31, [rdi+2944]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+792]{1to8}
 vpermq zmm25, zmm30, [rdi+2944]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm3
 vpermq zmm24, zmm30, [rdi+4992]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm3
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm3
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+6016], zmm27
 vpermq zmm26, zmm31, [rdi+3008]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+800]{1to8}
 vpermq zmm25, zmm30, [rdi+3008]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm4
 vpermq zmm24, zmm30, [rdi+5056]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm4
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm4
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+6080], zmm27
 vpermq zmm26, zmm31, [rdi+3072]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+808]{1to8}
 vpermq zmm25, zmm30, [rdi+3072]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm5
 vpermq zmm24, zmm30, [rdi+5120]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm5
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm5
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+6144], zmm27
 vpermq zmm26, zmm31, [rdi+3136]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+816]{1to8}
 vpermq zmm25, zmm30, [rdi+3136]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm6
 vpermq zmm24, zmm30, [rdi+5184]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm6
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm6
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+6208], zmm27
 vpermq zmm26, zmm31, [rdi+3200]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+824]{1to8}
 vpermq zmm25, zmm30, [rdi+3200]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm7
 vpermq zmm24, zmm30, [rdi+5248]
 vpsubq zmm27{k5}, zmm27, zmm24
 vpermq zmm23, zmm29, zmm7
 vpsubq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm28, zmm7
 vpsubq zmm27{k6}, zmm27, zmm22
 vmovdqu64 [rdi+6272], zmm27
 vmovdqu64 zmm31, [r10+1792]
 vmovdqu64 zmm30, [r10+1856]
 vmovdqu64 zmm29, [r10+1920]
 vmovdqu64 zmm28, [r10+1984]
 vpermq zmm26, zmm31, [rdi+2752]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+512]{1to8}
 vpermq zmm25, zmm30, [rdi+4800]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm0
 vpermq zmm24, zmm29, zmm0
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm0
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+2752]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8384], zmm27
 vpermq zmm26, zmm31, [rdi+2816]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+520]{1to8}
 vpermq zmm25, zmm30, [rdi+4864]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm1
 vpermq zmm24, zmm29, zmm1
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm1
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+2816]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8448], zmm27
 vpermq zmm26, zmm31, [rdi+2880]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+528]{1to8}
 vpermq zmm25, zmm30, [rdi+4928]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm2
 vpermq zmm24, zmm29, zmm2
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm2
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+2880]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8512], zmm27
 vpermq zmm26, zmm31, [rdi+2944]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+536]{1to8}
 vpermq zmm25, zmm30, [rdi+4992]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm3
 vpermq zmm24, zmm29, zmm3
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm3
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+2944]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8576], zmm27
 vpermq zmm26, zmm31, [rdi+3008]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+544]{1to8}
 vpermq zmm25, zmm30, [rdi+5056]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm4
 vpermq zmm24, zmm29, zmm4
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm4
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+3008]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8640], zmm27
 vpermq zmm26, zmm31, [rdi+3072]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+552]{1to8}
 vpermq zmm25, zmm30, [rdi+5120]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm5
 vpermq zmm24, zmm29, zmm5
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm5
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+3072]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8704], zmm27
 vpermq zmm26, zmm31, [rdi+3136]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+560]{1to8}
 vpermq zmm25, zmm30, [rdi+5184]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm6
 vpermq zmm24, zmm29, zmm6
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm6
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+3136]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8768], zmm27
 vpermq zmm26, zmm31, [rdi+3200]
 vmovdqu64 zmm27{k5}{z}, zmm26
 vpaddq zmm27, zmm27, QWORD PTR [r10+568]{1to8}
 vpermq zmm25, zmm30, [rdi+5248]
 vpaddq zmm27{k5}, zmm27, zmm25
 vpaddq zmm27{k6}, zmm27, zmm7
 vpermq zmm24, zmm29, zmm7
 vpaddq zmm27{k6}, zmm27, zmm24
 vpermq zmm23, zmm28, zmm7
 vpaddq zmm27{k6}, zmm27, zmm23
 vpermq zmm22, zmm30, [rdi+3200]
 vpsubq zmm27{k5}, zmm27, zmm22
 vmovdqu64 [rdi+8832], zmm27
 vmovdqu64 zmm31, [r10+2048]
 xor eax, eax
40:
 vpermq zmm29, zmm31, [rdi+rax*8+5824]
 vmovdqu64 [rdi+rax*8+2752], zmm29
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+2752]
 lea r12, [rdi+2752]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+2112]
 xor eax, eax
40:
 vpermq zmm29, zmm31, [rdi+rax*8+2752]
 vmovdqu64 [rdi+rax*8+5824], zmm29
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+5824]
 lea r12, [rdi+5824]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+2176]
 vmovdqu64 zmm30, [r10+1664]
 mov eax, 1
 kmovw k7, eax
 xor eax, eax
40:
 vpermq zmm28, zmm31, [rdi+rax*8+4800]
 vmovdqu64 zmm29{k3}{z}, zmm28
 vmovdqu64 zmm27, [rdi+rax*8+5824]
 vpaddq zmm29{k6}, zmm29, zmm27
 vmovdqu64 zmm26, [rdi+rax*8+5824]
 vpsllq zmm25, zmm26, 1
 vpaddq zmm29{k7}, zmm29, zmm25
 vmovdqu64 zmm24{k6}{z}, zmm27
 vpermq zmm23, zmm30, [rdi+rax*8+5824]
 vpsllq zmm22, zmm23, 1
 vpaddq zmm24{k2}, zmm24, zmm22
 vmovdqu64 [rdi+rax*8+2752], zmm29
 vmovdqu64 [rdi+rax*8+7872], zmm24
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+7872]
 lea r12, [rdi+7872]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+1728]
 vmovdqu64 zmm30, [r10+1472]
 xor eax, eax
40:
 vmovdqu64 zmm29{k5}{z}, [rdi+rax*8+8384]
 vpermq zmm28, zmm31, [rdi+rax*8+5824]
 vpaddq zmm29{k6}, zmm29, zmm28
 vpermq zmm26, zmm30, [rdi+rax*8+7872]
 vmovdqu64 [rdi+rax*8+2752], zmm29
 vmovdqu64 [rdi+rax*8+4800], zmm26
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+4800]
 lea r12, [rdi+4800]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+2240]
 vmovdqu64 zmm30, [r10+2304]
 vmovdqu64 zmm29, [r10+2368]
 xor eax, eax
40:
 vpermq zmm27, zmm31, [rdi+rax*8+8384]
 vmovdqu64 zmm28{k5}{z}, zmm27
 vpaddq zmm28{k6}, zmm28, [rdi+rax*8+5824]
 vpermq zmm25, zmm30, [rdi+rax*8+4800]
 vmovdqu64 zmm26{k5}{z}, zmm25
 vpaddq zmm26, zmm26, QWORD PTR [r10+rax+640]{1to8}
 vmovdqu64 zmm24, [rdi+rax*8+7872]
 vpsllq zmm23, zmm24, 1
 vpaddq zmm26{k6}, zmm26, zmm23
 vpermq zmm22, zmm29, [rdi+rax*8+4800]
 vpaddq zmm21, zmm22, zmm22
 vpaddq zmm21, zmm21, zmm22
 vpsubq zmm26{k6}, zmm26, zmm21
 vmovdqu64 [rdi+rax*8+2752], zmm28
 vmovdqu64 [rdi+rax*8+6848], zmm26
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+6848]
 lea r12, [rdi+6848]
 call qh_mulzm
 vmovdqu64 zmm31, [r10+2240]
 vmovdqu64 zmm30, [r10+2368]
 vpermq zmm28, zmm31, [rdi+7872]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+512]{1to8}
 vpermq zmm27, zmm30, zmm0
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm0
 vpsubq zmm29{k5}, zmm29, [rdi+4800]
 vmovdqu64 [rdi+6848], zmm29
 vpermq zmm28, zmm31, [rdi+7936]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+520]{1to8}
 vpermq zmm27, zmm30, zmm1
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm1
 vpsubq zmm29{k5}, zmm29, [rdi+4864]
 vmovdqu64 [rdi+6912], zmm29
 vpermq zmm28, zmm31, [rdi+8000]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+528]{1to8}
 vpermq zmm27, zmm30, zmm2
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm2
 vpsubq zmm29{k5}, zmm29, [rdi+4928]
 vmovdqu64 [rdi+6976], zmm29
 vpermq zmm28, zmm31, [rdi+8064]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+536]{1to8}
 vpermq zmm27, zmm30, zmm3
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm3
 vpsubq zmm29{k5}, zmm29, [rdi+4992]
 vmovdqu64 [rdi+7040], zmm29
 vpermq zmm28, zmm31, [rdi+8128]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+544]{1to8}
 vpermq zmm27, zmm30, zmm4
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm4
 vpsubq zmm29{k5}, zmm29, [rdi+5056]
 vmovdqu64 [rdi+7104], zmm29
 vpermq zmm28, zmm31, [rdi+8192]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+552]{1to8}
 vpermq zmm27, zmm30, zmm5
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm5
 vpsubq zmm29{k5}, zmm29, [rdi+5120]
 vmovdqu64 [rdi+7168], zmm29
 vpermq zmm28, zmm31, [rdi+8256]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+560]{1to8}
 vpermq zmm27, zmm30, zmm6
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm6
 vpsubq zmm29{k5}, zmm29, [rdi+5184]
 vmovdqu64 [rdi+7232], zmm29
 vpermq zmm28, zmm31, [rdi+8320]
 vmovdqu64 zmm29{k5}{z}, zmm28
 vpaddq zmm29, zmm29, QWORD PTR [r10+568]{1to8}
 vpermq zmm27, zmm30, zmm7
 vpaddq zmm29{k6}, zmm29, zmm27
 vpaddq zmm29{k6}, zmm29, zmm7
 vpsubq zmm29{k5}, zmm29, [rdi+5248]
 vmovdqu64 [rdi+7296], zmm29
 vmovdqu64 zmm31, [r10+2496]
 vmovdqu64 zmm30, [r10+2560]
 xor eax, eax
40:
 vpermq zmm28, zmm31, [rdi+rax*8+6848]
 vpaddq zmm29, zmm28, QWORD PTR [r10+rax+2432]{1to8}
 vpermq zmm27, zmm30, [rdi+rax*8+6848]
 vpsubq zmm29, zmm29, zmm27
 vpaddq zmm26, zmm27, zmm28
 vmovdqu64 [rdi+rax*8+6848], zmm29
 vmovdqu64 [rdi+rax*8+4800], zmm26
 add eax, 8
 cmp eax, 64
 jne 40b
 vmovdqu64 zmm31, [r10+2624]
 vmovdqu64 zmm30, [r10+2688]
 xor eax, eax
40:
 vpermq zmm28, zmm31, [rdi+rax*8+6848]
 vpermq zmm26, zmm30, [rdi+rax*8+6848]
 vmovdqu64 [rdi+rax*4+2752], ymm28
 vmovdqu64 [rdi+rax*4+3008], ymm26
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+2752]
 lea rdx, [rdi+3008]
 lea r12, [rdi+2752]
 call qh_mulym
 vmovdqu64 zmm31, [r10+2752]
 mov eax, 8
 kmovw k1, eax
 mov eax, 9
 kmovw k4, eax
 xor eax, eax
40:
 vmovdqu64 ymm29, [rdi+rax*4+2752]
 vmovdqu64 ymm30{k3}{z}, ymm29
 vpermq zmm28, zmm31, [rdi+rax*8+7872]
 vpaddq ymm30{k1}, ymm30, ymm28
 vmovdqu64 ymm27, [rdi+rax*4+2752]
 vpsllq ymm26, ymm27, 1
 vpaddq ymm30{k7}, ymm30, ymm26
 vmovdqu64 ymm25{k3}{z}, ymm29
 vpermq ymm24, [rdi+rax*4+2752], 36
 vpsllq ymm23, ymm24, 1
 vpaddq ymm25{k4}, ymm25, ymm23
 vmovdqu64 [rdi+rax*4+3008], ymm30
 vmovdqu64 [rdi+rax*4+5824], ymm25
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+3008]
 lea rdx, [rdi+5824]
 lea r12, [rdi+3008]
 call qh_mulym
 vmovdqu64 zmm31, [r10+2816]
 mov eax, 7
 kmovw k2, eax
 xor eax, eax
40:
 vmovdqu64 ymm30{k7}{z}, [rdi+rax*4+2752]
 vpermq zmm29, zmm31, [rdi+rax*8+4800]
 vpaddq ymm30{k3}, ymm30, ymm29
 vmovdqu64 ymm28, [rdi+rax*4+3008]
 vpsllq ymm27, ymm28, 1
 vpaddq ymm30{k1}, ymm30, ymm27
 vpermq ymm25, [rdi+rax*4+3008], 192
 vmovdqu64 ymm26{k2}{z}, ymm25
 vpsllq ymm24, ymm28, 1
 vpaddq ymm26{k1}, ymm26, ymm24
 vmovdqu64 [rdi+rax*4+5824], ymm30
 vmovdqu64 [rdi+rax*4+6080], ymm26
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5824]
 lea rdx, [rdi+6080]
 lea r12, [rdi+5824]
 call qh_mulym
 vmovdqu64 zmm31, [r10+2880]
 mov eax, 3
 kmovw k6, eax
 mov eax, 12
 kmovw k5, eax
 xor eax, eax
40:
 vpermq zmm29, zmm31, [rdi+rax*8+4800]
 vmovdqu64 ymm30{k6}{z}, ymm29
 vpermq ymm28, [rdi+rax*4+2752], 148
 vpaddq ymm30{k5}, ymm30, ymm28
 vpermq ymm26, [rdi+rax*4+5824], 224
 vmovdqu64 ymm27{k6}{z}, ymm26
 vpaddq ymm27, ymm27, QWORD PTR [r10+rax+640]{1to4}
 vpermq ymm25, [rdi+rax*4+3008], 148
 vpsllq ymm24, ymm25, 1
 vpaddq ymm27{k5}, ymm27, ymm24
 vpermq ymm23, [rdi+rax*4+5824], 148
 vpaddq ymm22, ymm23, ymm23
 vpaddq ymm22, ymm22, ymm23
 vpsubq ymm27{k5}, ymm27, ymm22
 vmovdqu64 [rdi+rax*4+6080], ymm30
 vmovdqu64 [rdi+rax*4+7872], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+6080]
 lea rdx, [rdi+7872]
 lea r12, [rdi+2752]
 call qh_mulym
 vpermq ymm30, [rdi+3008], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+512]{1to4}
 vpermq ymm29, ymm0, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm0
 vpermq ymm28, [rdi+5824], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2752], ymm31
 vpermq ymm30, [rdi+3040], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+520]{1to4}
 vpermq ymm29, ymm1, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm1
 vpermq ymm28, [rdi+5856], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2784], ymm31
 vpermq ymm30, [rdi+3072], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+528]{1to4}
 vpermq ymm29, ymm2, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm2
 vpermq ymm28, [rdi+5888], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2816], ymm31
 vpermq ymm30, [rdi+3104], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+536]{1to4}
 vpermq ymm29, ymm3, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm3
 vpermq ymm28, [rdi+5920], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2848], ymm31
 vpermq ymm30, [rdi+3136], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+544]{1to4}
 vpermq ymm29, ymm4, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm4
 vpermq ymm28, [rdi+5952], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2880], ymm31
 vpermq ymm30, [rdi+3168], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+552]{1to4}
 vpermq ymm29, ymm5, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm5
 vpermq ymm28, [rdi+5984], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2912], ymm31
 vpermq ymm30, [rdi+3200], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+560]{1to4}
 vpermq ymm29, ymm6, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm6
 vpermq ymm28, [rdi+6016], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2944], ymm31
 vpermq ymm30, [rdi+3232], 233
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+568]{1to4}
 vpermq ymm29, ymm7, 68
 vpaddq ymm31{k5}, ymm31, ymm29
 vpaddq ymm31{k5}, ymm31, ymm7
 vpermq ymm28, [rdi+6048], 233
 vpsubq ymm31{k6}, ymm31, ymm28
 vmovdqu64 [rdi+2976], ymm31
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+2752], 237
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+rax+512]{1to4}
 vpermq ymm29, [rdi+rax*4+5824], 244
 vpaddq ymm31{k5}, ymm31, ymm29
 vpermq ymm28, [rdi+rax*4+5824], 231
 vpsubq ymm31{k4}, ymm31, ymm28
 vmovdqu64 ymm27{k6}{z}, ymm30
 vpaddq ymm27{k7}, ymm27, ymm28
 vpermq ymm26, [rdi+rax*4+3008], 244
 vpaddq ymm27{k5}, ymm27, ymm26
 vmovdqu64 [rdi+rax*4+6080], ymm31
 vmovdqu64 [rdi+rax*4+7872], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+6080]
 lea rdx, [rdi+7872]
 lea r12, [rdi+3008]
 call qh_mulym
 mov eax, 2
 kmovw k3, eax
 mov eax, 14
 kmovw k2, eax
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+2752], 52
 vmovdqu64 ymm31{k5}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+rax+704]{1to4}
 vmovdqu64 ymm29, [rdi+rax*4+3008]
 vpaddq ymm28, ymm29, ymm29
 vpaddq ymm28, ymm28, ymm29
 vpaddq ymm31{k7}, ymm31, ymm28
 vpsubq ymm31{k3}, ymm31, [rdi+rax*4+2752]
 vpermq ymm26, [rdi+rax*4+3008], 84
 vmovdqu64 ymm27{k2}{z}, ymm26
 vpaddq ymm25, ymm29, ymm29
 vpaddq ymm25, ymm25, ymm29
 vpaddq ymm27{k7}, ymm27, ymm25
 vmovdqu64 [rdi+rax*4+6080], ymm31
 vmovdqu64 [rdi+rax*4+7872], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+6080]
 lea rdx, [rdi+7872]
 lea r12, [rdi+6080]
 call qh_mulym
 mov eax, 4
 kmovw k1, eax
 mov eax, 8
 kmovw k4, eax
 xor eax, eax
40:
 vmovdqu64 ymm30, [rdi+rax*4+3008]
 vmovdqu64 ymm31{k3}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+rax+512]{1to4}
 vpermq ymm29, [rdi+rax*4+6080], 196
 vpaddq ymm31{k1}, ymm31, ymm29
 vpermq ymm28, [rdi+rax*4+6080], 164
 vpaddq ymm31{k4}, ymm31, ymm28
 vmovdqu64 ymm27, [rdi+rax*4+3008]
 vpaddq ymm26, ymm27, ymm27
 vpaddq ymm26, ymm26, ymm27
 vpaddq ymm31{k7}, ymm31, ymm26
 vpermq ymm25, [rdi+rax*4+6080], 212
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k1}, ymm31, ymm24
 vpermq ymm23, [rdi+rax*4+6080], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 ymm22{k7}{z}, [rdi+rax*4+6080]
 vpaddq ymm22, ymm22, QWORD PTR [r10+rax+512]{1to4}
 vpaddq ymm22{k3}, ymm22, ymm30
 vpaddq ymm22{k1}, ymm22, ymm29
 vpermq ymm21, [rdi+rax*4+2752], 164
 vpaddq ymm22{k4}, ymm22, ymm21
 vpermq ymm20, [rdi+rax*4+6080], 229
 vpaddq ymm19, ymm20, ymm20
 vpaddq ymm19, ymm19, ymm20
 vpaddq ymm22{k7}, ymm22, ymm19
 vpsllq ymm18, ymm25, 1
 vpaddq ymm22{k1}, ymm22, ymm18
 vpsubq ymm22{k1}, ymm22, ymm23
 vmovdqu64 [rdi+rax*4+7872], ymm31
 vmovdqu64 [rdi+rax*4+8128], ymm22
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+7872]
 lea rdx, [rdi+8128]
 lea r12, [rdi+7872]
 call qh_mulym
 vpermq ymm30, ymm0, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+512]{1to4}
 vpermq ymm29, ymm0, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6080], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm0, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6080], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6080], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8128], ymm31
 vpermq ymm30, ymm1, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+520]{1to4}
 vpermq ymm29, ymm1, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6112], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm1, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6112], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6112], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8160], ymm31
 vpermq ymm30, ymm2, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+528]{1to4}
 vpermq ymm29, ymm2, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6144], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm2, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6144], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6144], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8192], ymm31
 vpermq ymm30, ymm3, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+536]{1to4}
 vpermq ymm29, ymm3, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6176], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm3, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6176], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6176], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8224], ymm31
 vpermq ymm30, ymm4, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+544]{1to4}
 vpermq ymm29, ymm4, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6208], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm4, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6208], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6208], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8256], ymm31
 vpermq ymm30, ymm5, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+552]{1to4}
 vpermq ymm29, ymm5, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6240], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm5, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6240], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6240], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8288], ymm31
 vpermq ymm30, ymm6, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+560]{1to4}
 vpermq ymm29, ymm6, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6272], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm6, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6272], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6272], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8320], ymm31
 vpermq ymm30, ymm7, 229
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+568]{1to4}
 vpermq ymm29, ymm7, 236
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+6304], 4
 vpaddq ymm31{k5}, ymm31, ymm28
 vpermq ymm27, ymm7, 224
 vpsllq ymm26, ymm27, 1
 vpaddq ymm31{k6}, ymm31, ymm26
 vpermq ymm25, [rdi+6304], 84
 vpsllq ymm24, ymm25, 1
 vpaddq ymm31{k5}, ymm31, ymm24
 vpermq ymm23, [rdi+6304], 244
 vpsubq ymm31{k1}, ymm31, ymm23
 vmovdqu64 [rdi+8352], ymm31
 mov eax, 5
 kmovw k2, eax
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+8128], 229
 vmovdqu64 ymm31{k2}{z}, ymm30
 vpaddq ymm31{k3}, ymm31, [rdi+rax*4+3008]
 vpaddq ymm31{k4}, ymm31, [rdi+rax*4+6080]
 vmovdqu64 ymm29, [rdi+rax*4+8128]
 vpsllq ymm28, ymm29, 1
 vpaddq ymm31{k4}, ymm31, ymm28
 vpermq ymm26, [rdi+rax*4+8128], 229
 vmovdqu64 ymm27{k7}{z}, ymm26
 vpermq ymm25, [rdi+rax*4+5824], 236
 vpaddq ymm27{k3}, ymm27, ymm25
 vpermq ymm24, [rdi+rax*4+8128], 196
 vpsllq ymm23, ymm24, 1
 vpaddq ymm27{k1}, ymm27, ymm23
 vpermq ymm22, [rdi+rax*4+7872], 164
 vpsllq ymm21, ymm22, 2
 vpaddq ymm27{k4}, ymm27, ymm21
 vmovdqu64 [rdi+rax*4+4800], ymm31
 vmovdqu64 [rdi+rax*4+5056], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+4800]
 lea rdx, [rdi+5056]
 lea r12, [rdi+4800]
 call qh_mulym
 mov eax, 7
 kmovw k6, eax
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+4800], 192
 vmovdqu64 ymm31{k6}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+rax+512]{1to4}
 vpermq ymm29, [rdi+rax*4+4800], 164
 vpaddq ymm31{k4}, ymm31, ymm29
 vpermq ymm28, [rdi+rax*4+4800], 255
 vpsubq ymm31{k6}, ymm31, ymm28
 vpermq ymm26, [rdi+rax*4+8128], 229
 vmovdqu64 ymm27{k7}{z}, ymm26
 vpaddq ymm27, ymm27, QWORD PTR [r10+rax+512]{1to4}
 vpermq ymm25, [rdi+rax*4+4800], 224
 vpaddq ymm27{k3}, ymm27, ymm25
 vpaddq ymm27{k1}, ymm27, [rdi+rax*4+6080]
 vpermq ymm24, [rdi+rax*4+4800], 236
 vpsubq ymm27{k3}, ymm27, ymm24
 vpermq ymm23, [rdi+rax*4+7872], 164
 vpsllq ymm22, ymm23, 2
 vpaddq ymm27{k4}, ymm27, ymm22
 vmovdqu64 [rdi+rax*4+5056], ymm31
 vmovdqu64 [rdi+rax*4+6848], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+5056]
 lea rdx, [rdi+6848]
 lea r12, [rdi+5056]
 call qh_mulym
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+6080], 236
 vmovdqu64 ymm31{k3}{z}, ymm30
 vpaddq ymm31{k1}, ymm31, [rdi+rax*4+5056]
 vpermq ymm29, [rdi+rax*4+4800], 100
 vpaddq ymm31{k4}, ymm31, ymm29
 vmovdqu64 ymm28, [rdi+rax*4+8128]
 vpsllq ymm27, ymm28, 1
 vpaddq ymm31{k7}, ymm31, ymm27
 vpermq ymm25, [rdi+rax*4+5056], 84
 vpermq ymm24, [rdi+rax*4+5056], 231
 vmovdqa64 ymm26, ymm25
 vpaddq ymm26{k7}, ymm26, ymm24
 vmovdqu64 [rdi+rax*4+6848], ymm31
 vmovdqu64 [rdi+rax*4+7104], ymm26
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+6848]
 lea rdx, [rdi+7104]
 lea r12, [rdi+6848]
 call qh_mulym
 mov eax, 13
 kmovw k5, eax
 mov eax, 3
 kmovw k2, eax
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+6848], 164
 vmovdqu64 ymm31{k5}{z}, ymm30
 vpaddq ymm31, ymm31, QWORD PTR [r10+rax+512]{1to4}
 vpermq ymm29, [rdi+rax*4+4800], 232
 vpaddq ymm31{k3}, ymm31, ymm29
 vpermq ymm28, [rdi+rax*4+5056], 229
 vpsubq ymm31{k7}, ymm31, ymm28
 vpermq ymm26, [rdi+rax*4+5056], 239
 vmovdqu64 ymm27{k2}{z}, ymm26
 vpaddq ymm27{k1}, ymm27, [rdi+rax*4+2752]
 vpermq ymm25, [rdi+rax*4+3008], 164
 vpaddq ymm27{k4}, ymm27, ymm25
 vpermq ymm24, [rdi+rax*4+5056], 224
 vpsllq ymm23, ymm24, 1
 vpaddq ymm27{k2}, ymm27, ymm23
 vmovdqu64 [rdi+rax*4+7104], ymm31
 vmovdqu64 [rdi+rax*4+8384], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+7104]
 lea rdx, [rdi+8384]
 lea r12, [rdi+7104]
 call qh_mulym
 xor eax, eax
40:
 vpermq ymm30, [rdi+rax*4+6848], 245
 vmovdqu64 ymm31{k5}{z}, ymm30
 vpermq ymm29, [rdi+rax*4+7104], 225
 vpaddq ymm31{k2}, ymm31, ymm29
 vpermq ymm28, [rdi+rax*4+7104], 232
 vpaddq ymm31{k3}, ymm31, ymm28
 vpermq ymm26, [rdi+rax*4+6848], 236
 vmovdqu64 ymm27{k3}{z}, ymm26
 vpermq ymm25, [rdi+rax*4+7104], 247
 vpsllq ymm24, ymm25, 2
 vpaddq ymm27{k5}, ymm27, ymm24
 vmovdqu64 [rdi+rax*4+8384], ymm31
 vmovdqu64 [rdi+rax*4+8640], ymm27
 add eax, 8
 cmp eax, 64
 jne 40b
 lea r8, [rdi+8384]
 lea rdx, [rdi+8640]
 lea r12, [rdi+8384]
 call qh_mulym
 vmovdqu64 [rdi+3008], ymm0
 vmovdqu64 [rdi+3040], ymm1
 vmovdqu64 [rdi+3072], ymm2
 vmovdqu64 [rdi+3104], ymm3
 vmovdqu64 [rdi+3136], ymm4
 vmovdqu64 [rdi+3168], ymm5
 vmovdqu64 [rdi+3200], ymm6
 vmovdqu64 [rdi+3232], ymm7
	vzeroupper
	movq xmm10, rsi
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -8589934591
	mov QWORD PTR [rdi+880], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+888], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+896], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+904], rax
	mov eax, 1
	mov QWORD PTR [rdi+912], rax
	xor eax, eax
	mov QWORD PTR [rdi+920], rax
	mov esi, 736
	mov edx, 736
	mov ecx, 880
	call m_vg_p384_mul_mod_p_adx
	mov esi, 784
	mov edx, 784
	mov ecx, 880
	call m_vg_p384_mul_mod_p_adx
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call m_vg_p384_mul_mod_p_adx
	mov rbx, QWORD PTR [rdi+1456]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]

 ret
.section .rodata
.p2align 6
qh_K: .quad 21474770420889,15045402493565,13086696144269,21805481853209,22011640283685,30532855398847,13198367392419,56589733177851924,42236030053515280,76005884188098528,61651957726576614,94870330010501079,75730104608620512,104163402288463872,80238102282502144,21865611658278,13692489367708,13176892030050,21947215773754,22003050348679,30678884286573,13164007653551,15212860061777930,10991147996676104,20556164181196784,16334383396945907,25627434200072172,19997956140695536,28165107036979200,21128254094049280,32567663272289,60742648727681,4294967296,4294967295,9259401935541272704,9259410765994033280,281474976710655,1118481,128849018910,4294967296,4369,69905,0,0,0,0,0,0,0,1,2,3,0,1,2,3,0,18446744073709551615,0,18446744073709551615,0,18446744073709551615,0,18446744073709551615,562962838323197,562949953421310,844412045230075,844424930131965,844424930131965,844424930131965,844424930131965,844424930131965,281483566645246,281474976710655,562941363486717,562949953421310,562949953421310,562949953421310,562949953421310,562949953421310,1125917086711804,1125899906842620,1407357703684088,1407374883553275,1407374883553275,1407374883553275,1407374883553275,1125899906842619,1407396358389755,1407374883553275,1688828385427446,1688849860263930,1688849860263930,1688849860263930,1688849860263930,1407374883553274,844437815033853,844424930131965,1125887021940730,1125899906842620,1125899906842620,1125899906842620,1125899906842620,844424930131964,4,5,6,7,0,1,2,3,5,7,2,3,4,5,6,7,1,3,2,3,4,5,6,7,0,1,5,7,4,5,6,7,0,1,1,3,4,5,6,7,0,2,3,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,2,0,4,5,6,7,0,1,3,0,4,2,6,7,0,5,7,3,4,5,6,7,0,0,0,0,0,0,0,0,1,3,2,3,0,4,2,6,0,1,1,2,4,5,6,7,0,0,2,3,4,5,6,7,0,1,2,3,0,0,0,0,3,4,5,6,4,5,6,7,1,1,2,2,4,5,6,7,0,1,2,3,2,2,3,3,0,1,2,3,0,0,1,1,1,0,3,2,1,0,3,2,2,2,2,2,2,2,0,0,0,3,2,3,4,5,6,7,4,5,6,7,4,5,6,7,4,4,4,4,4,5,6,7,0,1,2,3,0,1,2,3,1688875630067706,1688849860263930,1970299067170804,1970324836974585,1970324836974585,1970324836974585,1970324836974585,1688849860263929,1,3,5,7,4,5,6,7,0,2,4,6,4,5,6,7,0,2,3,0,4,5,6,7,1,1,0,0,4,5,6,7,0,1,2,1,4,5,6,7,0,0,1,3,4,5,6,7,2,3,2,3,4,5,6,7
.section .note.GNU-stack,"",@progbits
