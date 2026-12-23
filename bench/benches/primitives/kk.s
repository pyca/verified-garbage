.globl vgk_o4
vgk_o4:
vmovdqu64 ymm0, YMMWORD PTR [rdi]
vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
20:
vmovdqa64 ymm14, ymm17
vmovdqa64 ymm13, ymm1
vpternlogq ymm14, ymm3, ymm24, 150
vmovdqa64 ymm12, ymm18
vpternlogq ymm12, ymm21, ymm4, 150
vmovdqa64 ymm10, ymm0
vpternlogq ymm10, ymm19, ymm5, 150
vmovdqa64 ymm11, ymm16
vpternlogq ymm11, ymm2, ymm23, 150
vpternlogq ymm11, ymm7, ymm30, 150
vprorq ymm31, ymm11, 63
vpternlogq ymm13, ymm20, ymm22, 150
vpternlogq ymm10, ymm25, ymm28, 150
vpternlogq ymm22, ymm10, ymm31, 150
vpternlogq ymm13, ymm6, ymm29, 150
vpternlogq ymm6, ymm10, ymm31, 150
vpternlogq ymm12, ymm27, ymm9, 150
vpternlogq ymm20, ymm10, ymm31, 150
vpternlogq ymm29, ymm10, ymm31, 150
vpternlogq ymm1, ymm10, ymm31, 150
vprorq ymm31, ymm12, 63
vpternlogq ymm3, ymm11, ymm31, 150
vpternlogq ymm14, ymm26, ymm8, 150
vpternlogq ymm8, ymm11, ymm31, 150
vprorq ymm10, ymm10, 63
vpternlogq ymm18, ymm14, ymm10, 150
vpternlogq ymm17, ymm11, ymm31, 150
vpternlogq ymm26, ymm11, ymm31, 150
vpternlogq ymm24, ymm11, ymm31, 150
vprorq ymm11, ymm14, 63
vpternlogq ymm30, ymm13, ymm11, 150
vpternlogq ymm9, ymm14, ymm10, 150
vpternlogq ymm16, ymm13, ymm11, 150
vprorq ymm31, ymm13, 63
vpternlogq ymm28, ymm12, ymm31, 150
vpternlogq ymm25, ymm12, ymm31, 150
vpternlogq ymm0, ymm12, ymm31, 150
vpternlogq ymm19, ymm12, ymm31, 150
vpternlogq ymm5, ymm12, ymm31, 150
vprorq ymm12, ymm20, 20
vpternlogq ymm23, ymm13, ymm11, 150
vprorq ymm31, ymm22, 54
vprorq ymm20, ymm26, 43
vprorq ymm26, ymm9, 50
vprorq ymm9, ymm23, 21
vpternlogq ymm21, ymm14, ymm10, 150
vprorq ymm22, ymm6, 19
vprorq ymm5, ymm5, 61
vpternlogq ymm4, ymm14, ymm10, 150
vmovdqa64 ymm23, ymm12
vprorq ymm6, ymm17, 36
vpternlogq ymm27, ymm14, ymm10, 150
vprorq ymm14, ymm1, 63
vprorq ymm1, ymm24, 39
vpternlogq ymm23, ymm9, ymm20, 210
vprorq ymm17, ymm21, 44
vprorq ymm21, ymm30, 3
vpternlogq ymm7, ymm13, ymm11, 150
vpternlogq ymm2, ymm13, ymm11, 150
vprorq ymm24, ymm27, 56
vprorq ymm27, ymm2, 58
vprorq ymm13, ymm29, 62
vmovdqu64 ymm15, YMMWORD PTR [rdx]
vmovdqa64 ymm2, ymm9
vpternlogq ymm9, ymm20, ymm26, 210
vmovdqa64 ymm11, ymm21
vmovdqa64 ymm30, ymm22
vpternlogq ymm30, ymm21, ymm6, 210
vpternlogq ymm21, ymm6, ymm17, 210
vpternlogq ymm6, ymm17, ymm5, 210
vpternlogq ymm17, ymm5, ymm22, 210
vpternlogq ymm5, ymm22, ymm11, 210
vmovdqa64 ymm11, ymm9
vprorq ymm22, ymm8, 8
vprorq ymm8, ymm18, 37
vpternlogq ymm20, ymm26, ymm0, 210
vprorq ymm28, ymm28, 46
vprorq ymm19, ymm19, 28
vprorq ymm18, ymm7, 49
vpternlogq ymm26, ymm0, ymm12, 210
vmovdqa64 ymm7, ymm31
vprorq ymm29, ymm3, 9
vpternlogq ymm0, ymm12, ymm2, 210
vmovdqa64 ymm2, ymm14
vmovdqa64 ymm10, ymm27
vprorq ymm3, ymm4, 25
vpternlogq ymm2, ymm27, ymm1, 210
vpternlogq ymm27, ymm1, ymm24, 210
vpternlogq ymm1, ymm24, ymm28, 210
vpternlogq ymm11, ymm5, ymm1, 150
vprorq ymm25, ymm25, 23
vpxorq ymm0, ymm0, ymm15
vprorq ymm4, ymm16, 2
vmovdqa64 ymm16, ymm13
vpternlogq ymm24, ymm28, ymm14, 210
vpternlogq ymm28, ymm14, ymm10, 210
vmovdqa64 ymm10, ymm18
vmovdqa64 ymm14, ymm4
vmovdqa64 ymm12, ymm26
vpternlogq ymm12, ymm21, ymm28, 150
vpternlogq ymm7, ymm18, ymm22, 210
vpternlogq ymm18, ymm22, ymm8, 210
vpternlogq ymm22, ymm8, ymm19, 210
vpternlogq ymm8, ymm19, ymm31, 210
vpternlogq ymm19, ymm31, ymm10, 210
vpternlogq ymm16, ymm4, ymm29, 210
vpternlogq ymm4, ymm29, ymm3, 210
vpternlogq ymm29, ymm3, ymm25, 210
vpternlogq ymm12, ymm22, ymm16, 150
vpternlogq ymm3, ymm25, ymm13, 210
vmovdqa64 ymm10, ymm0
vprorq ymm31, ymm12, 63
vpternlogq ymm25, ymm13, ymm14, 210
vmovdqa64 ymm13, ymm23
vpternlogq ymm13, ymm17, ymm27, 150
vpternlogq ymm11, ymm7, ymm3, 150
vprorq ymm14, ymm11, 63
vpternlogq ymm10, ymm6, ymm2, 150
vpternlogq ymm13, ymm19, ymm29, 150
vpternlogq ymm10, ymm8, ymm4, 150
vpternlogq ymm17, ymm10, ymm14, 150
vpternlogq ymm23, ymm10, ymm14, 150
vpternlogq ymm19, ymm10, ymm14, 150
vpternlogq ymm29, ymm10, ymm14, 150
vpternlogq ymm27, ymm10, ymm14, 150
vmovdqa64 ymm14, ymm20
vpternlogq ymm14, ymm30, ymm24, 150
vpternlogq ymm30, ymm11, ymm31, 150
vpternlogq ymm14, ymm18, ymm25, 150
vprorq ymm10, ymm10, 63
vpternlogq ymm16, ymm14, ymm10, 150
vpternlogq ymm25, ymm11, ymm31, 150
vpternlogq ymm18, ymm11, ymm31, 150
vpternlogq ymm20, ymm11, ymm31, 150
vpternlogq ymm24, ymm11, ymm31, 150
vprorq ymm11, ymm14, 63
vpternlogq ymm3, ymm13, ymm11, 150
vprorq ymm31, ymm29, 62
vpternlogq ymm22, ymm14, ymm10, 150
vprorq ymm29, ymm13, 63
vpternlogq ymm6, ymm12, ymm29, 150
vpternlogq ymm0, ymm12, ymm29, 150
vpternlogq ymm28, ymm14, ymm10, 150
vpternlogq ymm21, ymm14, ymm10, 150
vpternlogq ymm26, ymm14, ymm10, 150
vprorq ymm10, ymm19, 19
vprorq ymm19, ymm20, 36
vprorq ymm20, ymm21, 44
vprorq ymm21, ymm3, 3
vpternlogq ymm4, ymm12, ymm29, 150
vpternlogq ymm2, ymm12, ymm29, 150
vprorq ymm2, ymm2, 61
vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
vpternlogq ymm8, ymm12, ymm29, 150
vprorq ymm12, ymm23, 63
vprorq ymm29, ymm17, 20
vprorq ymm17, ymm18, 43
vprorq ymm4, ymm4, 46
vpternlogq ymm1, ymm13, ymm11, 150
vprorq ymm18, ymm16, 50
vprorq ymm16, ymm1, 21
vpternlogq ymm5, ymm13, ymm11, 150
vmovdqa64 ymm3, ymm10
vpternlogq ymm3, ymm21, ymm19, 210
vprorq ymm23, ymm24, 39
vprorq ymm24, ymm22, 56
vprorq ymm22, ymm5, 58
vmovdqa64 ymm5, ymm16
vprorq ymm14, ymm27, 54
vmovdqa64 ymm1, ymm29
vpternlogq ymm1, ymm16, ymm17, 210
vpternlogq ymm16, ymm17, ymm18, 210
vpternlogq ymm9, ymm13, ymm11, 150
vpternlogq ymm17, ymm18, ymm0, 210
vpternlogq ymm7, ymm13, ymm11, 150
vpternlogq ymm18, ymm0, ymm29, 210
vpternlogq ymm0, ymm29, ymm5, 210
vmovdqa64 ymm13, ymm21
vmovdqa64 ymm5, ymm12
vprorq ymm6, ymm6, 28
vprorq ymm29, ymm30, 9
vprorq ymm30, ymm28, 25
vprorq ymm28, ymm9, 2
vprorq ymm27, ymm25, 8
vprorq ymm25, ymm26, 37
vprorq ymm26, ymm7, 49
vpxorq ymm0, ymm0, ymm15
vpternlogq ymm5, ymm22, ymm23, 210
vmovdqa64 ymm11, ymm22
vpternlogq ymm22, ymm23, ymm24, 210
vpternlogq ymm23, ymm24, ymm4, 210
vpternlogq ymm24, ymm4, ymm12, 210
vpternlogq ymm4, ymm12, ymm11, 210
vpternlogq ymm21, ymm19, ymm20, 210
vpternlogq ymm19, ymm20, ymm2, 210
vmovdqa64 ymm9, ymm31
vmovdqa64 ymm12, ymm28
vpternlogq ymm20, ymm2, ymm10, 210
vmovdqa64 ymm11, ymm26
vmovdqa64 ymm7, ymm14
vpternlogq ymm7, ymm26, ymm27, 210
vpternlogq ymm26, ymm27, ymm25, 210
vprorq ymm8, ymm8, 23
vpternlogq ymm9, ymm28, ymm29, 210
vpternlogq ymm28, ymm29, ymm30, 210
vpternlogq ymm27, ymm25, ymm6, 210
vpternlogq ymm29, ymm30, ymm8, 210
vpternlogq ymm30, ymm8, ymm31, 210
vpternlogq ymm2, ymm10, ymm13, 210
vpternlogq ymm25, ymm6, ymm14, 210
vpternlogq ymm6, ymm14, ymm11, 210
vpternlogq ymm8, ymm31, ymm12, 210
add rdx, 64
cmp rdx, rcx
jne 20b
vmovdqu64 YMMWORD PTR [rdi], ymm0
vmovdqu64 YMMWORD PTR [rdi+32], ymm1
vmovdqu64 YMMWORD PTR [rdi+64], ymm16
vmovdqu64 YMMWORD PTR [rdi+96], ymm17
vmovdqu64 YMMWORD PTR [rdi+128], ymm18
vmovdqu64 YMMWORD PTR [rdi+160], ymm19
vmovdqu64 YMMWORD PTR [rdi+192], ymm20
vmovdqu64 YMMWORD PTR [rdi+224], ymm2
vmovdqu64 YMMWORD PTR [rdi+256], ymm3
vmovdqu64 YMMWORD PTR [rdi+288], ymm21
vmovdqu64 YMMWORD PTR [rdi+320], ymm5
vmovdqu64 YMMWORD PTR [rdi+352], ymm22
vmovdqu64 YMMWORD PTR [rdi+384], ymm23
vmovdqu64 YMMWORD PTR [rdi+416], ymm24
vmovdqu64 YMMWORD PTR [rdi+448], ymm4
vmovdqu64 YMMWORD PTR [rdi+480], ymm25
vmovdqu64 YMMWORD PTR [rdi+512], ymm6
vmovdqu64 YMMWORD PTR [rdi+544], ymm7
vmovdqu64 YMMWORD PTR [rdi+576], ymm26
vmovdqu64 YMMWORD PTR [rdi+608], ymm27
vmovdqu64 YMMWORD PTR [rdi+640], ymm28
vmovdqu64 YMMWORD PTR [rdi+672], ymm29
vmovdqu64 YMMWORD PTR [rdi+704], ymm30
vmovdqu64 YMMWORD PTR [rdi+736], ymm8
vmovdqu64 YMMWORD PTR [rdi+768], ymm9
ret
.globl vgk_o8
vgk_o8:
vmovdqu64 ymm0, YMMWORD PTR [rdi]
vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
vinserti64x4 zmm0, zmm0, YMMWORD PTR [rsi], 1
vinserti64x4 zmm1, zmm1, YMMWORD PTR [rsi+32], 1
vinserti64x4 zmm16, zmm16, YMMWORD PTR [rsi+64], 1
vinserti64x4 zmm17, zmm17, YMMWORD PTR [rsi+96], 1
vinserti64x4 zmm18, zmm18, YMMWORD PTR [rsi+128], 1
vinserti64x4 zmm19, zmm19, YMMWORD PTR [rsi+160], 1
vinserti64x4 zmm20, zmm20, YMMWORD PTR [rsi+192], 1
vinserti64x4 zmm2, zmm2, YMMWORD PTR [rsi+224], 1
vinserti64x4 zmm3, zmm3, YMMWORD PTR [rsi+256], 1
vinserti64x4 zmm21, zmm21, YMMWORD PTR [rsi+288], 1
vinserti64x4 zmm5, zmm5, YMMWORD PTR [rsi+320], 1
vinserti64x4 zmm22, zmm22, YMMWORD PTR [rsi+352], 1
vinserti64x4 zmm23, zmm23, YMMWORD PTR [rsi+384], 1
vinserti64x4 zmm24, zmm24, YMMWORD PTR [rsi+416], 1
vinserti64x4 zmm4, zmm4, YMMWORD PTR [rsi+448], 1
vinserti64x4 zmm25, zmm25, YMMWORD PTR [rsi+480], 1
vinserti64x4 zmm6, zmm6, YMMWORD PTR [rsi+512], 1
vinserti64x4 zmm7, zmm7, YMMWORD PTR [rsi+544], 1
vinserti64x4 zmm26, zmm26, YMMWORD PTR [rsi+576], 1
vinserti64x4 zmm27, zmm27, YMMWORD PTR [rsi+608], 1
vinserti64x4 zmm28, zmm28, YMMWORD PTR [rsi+640], 1
vinserti64x4 zmm29, zmm29, YMMWORD PTR [rsi+672], 1
vinserti64x4 zmm30, zmm30, YMMWORD PTR [rsi+704], 1
vinserti64x4 zmm8, zmm8, YMMWORD PTR [rsi+736], 1
vinserti64x4 zmm9, zmm9, YMMWORD PTR [rsi+768], 1
20:
vmovdqa64 zmm12, zmm18
vmovdqa64 zmm14, zmm17
vmovdqa64 zmm13, zmm1
vpternlogq zmm13, zmm20, zmm22, 150
vpternlogq zmm14, zmm3, zmm24, 150
vmovdqa64 zmm11, zmm16
vpternlogq zmm11, zmm2, zmm23, 150
vmovdqa64 zmm31, zmm0
vpternlogq zmm14, zmm26, zmm8, 150
vpternlogq zmm13, zmm6, zmm29, 150
vpternlogq zmm11, zmm7, zmm30, 150
vprorq zmm10, zmm11, 63
vpternlogq zmm31, zmm19, zmm5, 150
vpternlogq zmm31, zmm25, zmm28, 150
vpternlogq zmm22, zmm31, zmm10, 150
vpternlogq zmm20, zmm31, zmm10, 150
vpternlogq zmm6, zmm31, zmm10, 150
vpternlogq zmm1, zmm31, zmm10, 150
vpternlogq zmm29, zmm31, zmm10, 150
vprorq zmm10, zmm31, 63
vpternlogq zmm12, zmm21, zmm4, 150
vpternlogq zmm4, zmm14, zmm10, 150
vpternlogq zmm12, zmm27, zmm9, 150
vpternlogq zmm21, zmm14, zmm10, 150
vpternlogq zmm18, zmm14, zmm10, 150
vpternlogq zmm9, zmm14, zmm10, 150
vpternlogq zmm27, zmm14, zmm10, 150
vprorq zmm31, zmm12, 63
vpternlogq zmm8, zmm11, zmm31, 150
vpternlogq zmm3, zmm11, zmm31, 150
vpternlogq zmm24, zmm11, zmm31, 150
vprorq zmm10, zmm14, 63
vpternlogq zmm7, zmm13, zmm10, 150
vpternlogq zmm30, zmm13, zmm10, 150
vpternlogq zmm16, zmm13, zmm10, 150
vprorq zmm14, zmm13, 63
vpternlogq zmm26, zmm11, zmm31, 150
vpternlogq zmm5, zmm12, zmm14, 150
vprorq zmm5, zmm5, 61
vpternlogq zmm17, zmm11, zmm31, 150
vprorq zmm31, zmm20, 20
vprorq zmm20, zmm26, 43
vprorq zmm26, zmm9, 50
vpternlogq zmm23, zmm13, zmm10, 150
vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
vpternlogq zmm2, zmm13, zmm10, 150
vprorq zmm10, zmm6, 19
vprorq zmm6, zmm17, 36
vprorq zmm17, zmm21, 44
vprorq zmm21, zmm30, 3
vprorq zmm9, zmm23, 21
vmovdqa64 zmm23, zmm31
vpternlogq zmm23, zmm9, zmm20, 210
vprorq zmm13, zmm1, 63
vprorq zmm1, zmm24, 39
vmovdqa64 zmm30, zmm10
vmovdqa64 zmm11, zmm9
vpternlogq zmm25, zmm12, zmm14, 150
vprorq zmm24, zmm27, 56
vpternlogq zmm28, zmm12, zmm14, 150
vprorq zmm28, zmm28, 46
vpternlogq zmm19, zmm12, zmm14, 150
vpternlogq zmm0, zmm12, zmm14, 150
vmovdqa64 zmm12, zmm21
vprorq zmm14, zmm22, 54
vprorq zmm22, zmm8, 8
vprorq zmm8, zmm18, 37
vpternlogq zmm9, zmm20, zmm26, 210
vpternlogq zmm20, zmm26, zmm0, 210
vpternlogq zmm26, zmm0, zmm31, 210
vpternlogq zmm0, zmm31, zmm11, 210
vpxorq zmm0, zmm0, zmm15
vprorq zmm27, zmm2, 58
vprorq zmm18, zmm7, 49
vpternlogq zmm30, zmm21, zmm6, 210
vpternlogq zmm21, zmm6, zmm17, 210
vpternlogq zmm6, zmm17, zmm5, 210
vpternlogq zmm17, zmm5, zmm10, 210
vprorq zmm31, zmm29, 62
vprorq zmm29, zmm3, 9
vprorq zmm3, zmm4, 25
vmovdqa64 zmm11, zmm18
vmovdqa64 zmm2, zmm13
vprorq zmm25, zmm25, 23
vprorq zmm19, zmm19, 28
vpternlogq zmm2, zmm27, zmm1, 210
vmovdqa64 zmm7, zmm27
vpternlogq zmm27, zmm1, zmm24, 210
vpternlogq zmm1, zmm24, zmm28, 210
vprorq zmm4, zmm16, 2
vmovdqa64 zmm16, zmm31
vpternlogq zmm24, zmm28, zmm13, 210
vpternlogq zmm28, zmm13, zmm7, 210
vpternlogq zmm5, zmm10, zmm12, 210
vmovdqa64 zmm10, zmm0
vmovdqa64 zmm7, zmm14
vpternlogq zmm7, zmm18, zmm22, 210
vmovdqa64 zmm13, zmm23
vpternlogq zmm18, zmm22, zmm8, 210
vpternlogq zmm22, zmm8, zmm19, 210
vpternlogq zmm8, zmm19, zmm14, 210
vmovdqa64 zmm12, zmm4
vpternlogq zmm16, zmm4, zmm29, 210
vpternlogq zmm4, zmm29, zmm3, 210
vpternlogq zmm29, zmm3, zmm25, 210
vpternlogq zmm3, zmm25, zmm31, 210
vpternlogq zmm25, zmm31, zmm12, 210
vmovdqa64 zmm12, zmm26
vpternlogq zmm12, zmm21, zmm28, 150
vpternlogq zmm19, zmm14, zmm11, 210
vmovdqa64 zmm11, zmm9
vmovdqa64 zmm14, zmm20
vpternlogq zmm12, zmm22, zmm16, 150
vpternlogq zmm13, zmm17, zmm27, 150
vpternlogq zmm13, zmm19, zmm29, 150
vpternlogq zmm10, zmm6, zmm2, 150
vpternlogq zmm11, zmm5, zmm1, 150
vpternlogq zmm10, zmm8, zmm4, 150
vpternlogq zmm11, zmm7, zmm3, 150
vprorq zmm31, zmm11, 63
vpternlogq zmm17, zmm10, zmm31, 150
vpternlogq zmm27, zmm10, zmm31, 150
vpternlogq zmm29, zmm10, zmm31, 150
vpternlogq zmm19, zmm10, zmm31, 150
vpternlogq zmm23, zmm10, zmm31, 150
vprorq zmm31, zmm12, 63
vpternlogq zmm14, zmm30, zmm24, 150
vpternlogq zmm24, zmm11, zmm31, 150
vpternlogq zmm30, zmm11, zmm31, 150
vpternlogq zmm14, zmm18, zmm25, 150
vpternlogq zmm18, zmm11, zmm31, 150
vbroadcasti32x4 zmm15, XMMWORD PTR [rdx+32]
vpternlogq zmm20, zmm11, zmm31, 150
vpternlogq zmm25, zmm11, zmm31, 150
vprorq zmm11, zmm13, 63
vpternlogq zmm8, zmm12, zmm11, 150
vpternlogq zmm4, zmm12, zmm11, 150
vprorq zmm31, zmm14, 63
vpternlogq zmm2, zmm12, zmm11, 150
vprorq zmm2, zmm2, 61
vpternlogq zmm0, zmm12, zmm11, 150
vpternlogq zmm6, zmm12, zmm11, 150
vprorq zmm12, zmm10, 63
vprorq zmm10, zmm19, 19
vpternlogq zmm26, zmm14, zmm12, 150
vprorq zmm19, zmm20, 36
vpternlogq zmm21, zmm14, zmm12, 150
vprorq zmm20, zmm21, 44
vpternlogq zmm3, zmm13, zmm31, 150
vprorq zmm21, zmm3, 3
vpternlogq zmm16, zmm14, zmm12, 150
vprorq zmm11, zmm17, 20
vprorq zmm17, zmm18, 43
vprorq zmm18, zmm16, 50
vprorq zmm4, zmm4, 46
vpternlogq zmm1, zmm13, zmm31, 150
vprorq zmm16, zmm1, 21
vmovdqa64 zmm1, zmm11
vpternlogq zmm28, zmm14, zmm12, 150
vpternlogq zmm9, zmm13, zmm31, 150
vpternlogq zmm7, zmm13, zmm31, 150
vpternlogq zmm5, zmm13, zmm31, 150
vprorq zmm13, zmm23, 63
vprorq zmm23, zmm24, 39
vpternlogq zmm22, zmm14, zmm12, 150
vprorq zmm12, zmm29, 62
vprorq zmm24, zmm22, 56
vprorq zmm22, zmm5, 58
vprorq zmm14, zmm27, 54
vmovdqa64 zmm3, zmm10
vpternlogq zmm3, zmm21, zmm19, 210
vmovdqa64 zmm31, zmm21
vpternlogq zmm21, zmm19, zmm20, 210
vpternlogq zmm1, zmm16, zmm17, 210
vprorq zmm29, zmm30, 9
vprorq zmm27, zmm25, 8
vpternlogq zmm19, zmm20, zmm2, 210
vprorq zmm6, zmm6, 28
vpternlogq zmm20, zmm2, zmm10, 210
vprorq zmm25, zmm26, 37
vprorq zmm26, zmm7, 49
vpternlogq zmm2, zmm10, zmm31, 210
vmovdqa64 zmm31, zmm26
vmovdqa64 zmm7, zmm14
vprorq zmm30, zmm28, 25
vprorq zmm28, zmm9, 2
vpternlogq zmm7, zmm26, zmm27, 210
vmovdqa64 zmm5, zmm16
vpternlogq zmm16, zmm17, zmm18, 210
vpternlogq zmm17, zmm18, zmm0, 210
vpternlogq zmm18, zmm0, zmm11, 210
vprorq zmm8, zmm8, 23
vpternlogq zmm0, zmm11, zmm5, 210
vmovdqa64 zmm5, zmm13
vpternlogq zmm5, zmm22, zmm23, 210
vmovdqa64 zmm10, zmm22
vpternlogq zmm22, zmm23, zmm24, 210
vpternlogq zmm26, zmm27, zmm25, 210
vpternlogq zmm27, zmm25, zmm6, 210
vmovdqa64 zmm11, zmm28
vpxorq zmm0, zmm0, zmm15
vpternlogq zmm23, zmm24, zmm4, 210
vpternlogq zmm24, zmm4, zmm13, 210
vmovdqa64 zmm9, zmm12
vpternlogq zmm9, zmm28, zmm29, 210
vpternlogq zmm28, zmm29, zmm30, 210
vpternlogq zmm29, zmm30, zmm8, 210
vpternlogq zmm30, zmm8, zmm12, 210
vpternlogq zmm25, zmm6, zmm14, 210
vpternlogq zmm4, zmm13, zmm10, 210
vpternlogq zmm8, zmm12, zmm11, 210
vpternlogq zmm6, zmm14, zmm31, 210
add rdx, 64
cmp rdx, rcx
jne 20b
vmovdqu64 YMMWORD PTR [rdi], ymm0
vmovdqu64 YMMWORD PTR [rdi+32], ymm1
vmovdqu64 YMMWORD PTR [rdi+64], ymm16
vmovdqu64 YMMWORD PTR [rdi+96], ymm17
vmovdqu64 YMMWORD PTR [rdi+128], ymm18
vmovdqu64 YMMWORD PTR [rdi+160], ymm19
vmovdqu64 YMMWORD PTR [rdi+192], ymm20
vmovdqu64 YMMWORD PTR [rdi+224], ymm2
vmovdqu64 YMMWORD PTR [rdi+256], ymm3
vmovdqu64 YMMWORD PTR [rdi+288], ymm21
vmovdqu64 YMMWORD PTR [rdi+320], ymm5
vmovdqu64 YMMWORD PTR [rdi+352], ymm22
vmovdqu64 YMMWORD PTR [rdi+384], ymm23
vmovdqu64 YMMWORD PTR [rdi+416], ymm24
vmovdqu64 YMMWORD PTR [rdi+448], ymm4
vmovdqu64 YMMWORD PTR [rdi+480], ymm25
vmovdqu64 YMMWORD PTR [rdi+512], ymm6
vmovdqu64 YMMWORD PTR [rdi+544], ymm7
vmovdqu64 YMMWORD PTR [rdi+576], ymm26
vmovdqu64 YMMWORD PTR [rdi+608], ymm27
vmovdqu64 YMMWORD PTR [rdi+640], ymm28
vmovdqu64 YMMWORD PTR [rdi+672], ymm29
vmovdqu64 YMMWORD PTR [rdi+704], ymm30
vmovdqu64 YMMWORD PTR [rdi+736], ymm8
vmovdqu64 YMMWORD PTR [rdi+768], ymm9
vextracti64x4 YMMWORD PTR [rsi], zmm0, 1
vextracti64x4 YMMWORD PTR [rsi+32], zmm1, 1
vextracti64x4 YMMWORD PTR [rsi+64], zmm16, 1
vextracti64x4 YMMWORD PTR [rsi+96], zmm17, 1
vextracti64x4 YMMWORD PTR [rsi+128], zmm18, 1
vextracti64x4 YMMWORD PTR [rsi+160], zmm19, 1
vextracti64x4 YMMWORD PTR [rsi+192], zmm20, 1
vextracti64x4 YMMWORD PTR [rsi+224], zmm2, 1
vextracti64x4 YMMWORD PTR [rsi+256], zmm3, 1
vextracti64x4 YMMWORD PTR [rsi+288], zmm21, 1
vextracti64x4 YMMWORD PTR [rsi+320], zmm5, 1
vextracti64x4 YMMWORD PTR [rsi+352], zmm22, 1
vextracti64x4 YMMWORD PTR [rsi+384], zmm23, 1
vextracti64x4 YMMWORD PTR [rsi+416], zmm24, 1
vextracti64x4 YMMWORD PTR [rsi+448], zmm4, 1
vextracti64x4 YMMWORD PTR [rsi+480], zmm25, 1
vextracti64x4 YMMWORD PTR [rsi+512], zmm6, 1
vextracti64x4 YMMWORD PTR [rsi+544], zmm7, 1
vextracti64x4 YMMWORD PTR [rsi+576], zmm26, 1
vextracti64x4 YMMWORD PTR [rsi+608], zmm27, 1
vextracti64x4 YMMWORD PTR [rsi+640], zmm28, 1
vextracti64x4 YMMWORD PTR [rsi+672], zmm29, 1
vextracti64x4 YMMWORD PTR [rsi+704], zmm30, 1
vextracti64x4 YMMWORD PTR [rsi+736], zmm8, 1
vextracti64x4 YMMWORD PTR [rsi+768], zmm9, 1
ret
.globl vgk_z4
vgk_z4:
vmovdqu64 ymm0, YMMWORD PTR [rdi]
vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
20:
vpxorq ymm12, ymm0, ymm19
vpxorq ymm11, ymm16, ymm2
vpxorq ymm10, ymm18, ymm21
vpxorq ymm10, ymm10, ymm4
vpxorq ymm11, ymm11, ymm23
vpternlogq ymm10, ymm27, ymm9, 150
vpxorq ymm15, ymm1, ymm20
vprorq ymm31, ymm10, 63
vpxorq ymm15, ymm15, ymm22
vpxorq ymm14, ymm17, ymm3
vpxorq ymm13, ymm14, ymm24
vpternlogq ymm15, ymm6, ymm29, 150
vprorq ymm14, ymm15, 63
vpxorq ymm14, ymm14, ymm10
vpxorq ymm12, ymm12, ymm5
vpxorq ymm0, ymm0, ymm14
vpternlogq ymm11, ymm7, ymm30, 150
vpxorq ymm10, ymm31, ymm11
vprorq ymm11, ymm11, 63
vpternlogq ymm12, ymm25, ymm28, 150
vpxorq ymm11, ymm11, ymm12
vprorq ymm12, ymm12, 63
vpternlogq ymm13, ymm26, ymm8, 150
vpxorq ymm12, ymm12, ymm13
vpxorq ymm20, ymm20, ymm11
vprorq ymm13, ymm13, 63
vpxorq ymm13, ymm13, ymm15
vpxorq ymm9, ymm9, ymm12
vprorq ymm15, ymm20, 20
vpxorq ymm27, ymm27, ymm12
vpxorq ymm31, ymm26, ymm10
vprorq ymm26, ymm9, 50
vpxorq ymm9, ymm23, ymm13
vmovdqa64 ymm23, ymm15
vprorq ymm9, ymm9, 21
vpxorq ymm18, ymm18, ymm12
vprorq ymm20, ymm31, 43
vpternlogq ymm23, ymm9, ymm20, 210
vpxorq ymm4, ymm4, ymm12
vpxorq ymm12, ymm21, ymm12
vpxorq ymm31, ymm5, ymm14
vpxorq ymm21, ymm30, ymm13
vprorq ymm5, ymm31, 61
vpxorq ymm28, ymm28, ymm14
vpxorq ymm31, ymm17, ymm10
vprorq ymm17, ymm12, 44
vmovdqa64 ymm30, ymm9
vprorq ymm28, ymm28, 46
vpxorq ymm12, ymm6, ymm11
vprorq ymm6, ymm31, 36
vpxorq ymm31, ymm8, ymm10
vpxorq ymm1, ymm1, ymm11
vpternlogq ymm9, ymm20, ymm26, 210
vpternlogq ymm20, ymm26, ymm0, 210
vprorq ymm21, ymm21, 3
vpternlogq ymm26, ymm0, ymm15, 210
vpternlogq ymm0, ymm15, ymm30, 210
vmovdqu64 ymm15, YMMWORD PTR [rdx]
vpxorq ymm0, ymm0, ymm15
vprorq ymm15, ymm12, 19
vprorq ymm12, ymm1, 63
vpxorq ymm2, ymm2, ymm13
vmovdqa64 ymm30, ymm15
vpxorq ymm25, ymm25, ymm14
vprorq ymm25, ymm25, 23
vpxorq ymm1, ymm24, ymm10
vprorq ymm24, ymm27, 56
vpternlogq ymm30, ymm21, ymm6, 210
vprorq ymm1, ymm1, 39
vpxorq ymm7, ymm7, ymm13
vprorq ymm27, ymm2, 58
vprorq ymm8, ymm18, 37
vprorq ymm18, ymm7, 49
vpxorq ymm3, ymm3, ymm10
vmovdqa64 ymm2, ymm21
vpxorq ymm22, ymm22, ymm11
vprorq ymm10, ymm22, 54
vpternlogq ymm21, ymm6, ymm17, 210
vpternlogq ymm6, ymm17, ymm5, 210
vpternlogq ymm17, ymm5, ymm15, 210
vpternlogq ymm5, ymm15, ymm2, 210
vmovdqa64 ymm7, ymm10
vpxorq ymm19, ymm19, ymm14
vprorq ymm19, ymm19, 28
vprorq ymm22, ymm31, 8
vmovdqa64 ymm31, ymm27
vpxorq ymm11, ymm29, ymm11
vprorq ymm29, ymm3, 9
vmovdqa64 ymm2, ymm12
vpxorq ymm16, ymm16, ymm13
vpternlogq ymm2, ymm27, ymm1, 210
vpternlogq ymm27, ymm1, ymm24, 210
vpternlogq ymm1, ymm24, ymm28, 210
vpternlogq ymm24, ymm28, ymm12, 210
vprorq ymm3, ymm4, 25
vprorq ymm4, ymm16, 2
vpternlogq ymm7, ymm18, ymm22, 210
vpternlogq ymm28, ymm12, ymm31, 210
vmovdqa64 ymm12, ymm18
vpternlogq ymm18, ymm22, ymm8, 210
vpternlogq ymm22, ymm8, ymm19, 210
vpternlogq ymm8, ymm19, ymm10, 210
vpternlogq ymm19, ymm10, ymm12, 210
vprorq ymm14, ymm11, 62
vmovdqa64 ymm16, ymm14
vpxorq ymm11, ymm26, ymm21
vpternlogq ymm16, ymm4, ymm29, 210
vmovdqa64 ymm10, ymm4
vpternlogq ymm4, ymm29, ymm3, 210
vpternlogq ymm29, ymm3, ymm25, 210
vpxorq ymm31, ymm23, ymm17
vpternlogq ymm3, ymm25, ymm14, 210
vpxorq ymm12, ymm0, ymm6
vpxorq ymm15, ymm31, ymm27
vpternlogq ymm15, ymm19, ymm29, 150
vprorq ymm13, ymm15, 63
vpternlogq ymm25, ymm14, ymm10, 210
vpxorq ymm31, ymm11, ymm28
vpxorq ymm10, ymm9, ymm5
vpternlogq ymm31, ymm22, ymm16, 150
vpxorq ymm14, ymm13, ymm31
vpxorq ymm13, ymm10, ymm1
vpternlogq ymm13, ymm7, ymm3, 150
vprorq ymm11, ymm13, 63
vprorq ymm10, ymm31, 63
vpxorq ymm31, ymm20, ymm30
vpxorq ymm10, ymm10, ymm13
vpxorq ymm13, ymm31, ymm24
vpxorq ymm31, ymm12, ymm2
vpternlogq ymm13, ymm18, ymm25, 150
vpternlogq ymm31, ymm8, ymm4, 150
vprorq ymm12, ymm31, 63
vpxorq ymm11, ymm11, ymm31
vprorq ymm31, ymm13, 63
vpxorq ymm12, ymm12, ymm13
vpxorq ymm13, ymm31, ymm15
vpxorq ymm15, ymm17, ymm11
vpxorq ymm31, ymm1, ymm13
vpxorq ymm0, ymm0, ymm14
vpxorq ymm17, ymm18, ymm10
vpxorq ymm18, ymm16, ymm12
vprorq ymm16, ymm31, 21
vprorq ymm17, ymm17, 43
vprorq ymm15, ymm15, 20
vmovdqa64 ymm1, ymm15
vpternlogq ymm1, ymm16, ymm17, 210
vprorq ymm18, ymm18, 50
vmovdqa64 ymm31, ymm16
vpxorq ymm4, ymm4, ymm14
vpxorq ymm2, ymm2, ymm14
vpternlogq ymm16, ymm17, ymm18, 210
vpternlogq ymm17, ymm18, ymm0, 210
vpternlogq ymm18, ymm0, ymm15, 210
vpxorq ymm20, ymm20, ymm10
vpternlogq ymm0, ymm15, ymm31, 210
vpxorq ymm15, ymm19, ymm11
vprorq ymm19, ymm20, 36
vprorq ymm31, ymm15, 19
vpxorq ymm20, ymm21, ymm12
vprorq ymm20, ymm20, 44
vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
vpxorq ymm0, ymm0, ymm15
vpxorq ymm21, ymm3, ymm13
vprorq ymm21, ymm21, 3
vpxorq ymm3, ymm23, ymm11
vprorq ymm2, ymm2, 61
vpxorq ymm7, ymm7, ymm13
vpxorq ymm6, ymm6, ymm14
vpxorq ymm23, ymm24, ymm10
vpxorq ymm24, ymm22, ymm12
vpxorq ymm15, ymm5, ymm13
vprorq ymm22, ymm15, 58
vpxorq ymm5, ymm25, ymm10
vprorq ymm23, ymm23, 39
vmovdqa64 ymm15, ymm21
vpxorq ymm14, ymm8, ymm14
vprorq ymm8, ymm3, 63
vpxorq ymm27, ymm27, ymm11
vpxorq ymm29, ymm29, ymm11
vmovdqa64 ymm3, ymm31
vprorq ymm24, ymm24, 56
vprorq ymm4, ymm4, 46
vpternlogq ymm3, ymm21, ymm19, 210
vpternlogq ymm21, ymm19, ymm20, 210
vpternlogq ymm19, ymm20, ymm2, 210
vpternlogq ymm20, ymm2, ymm31, 210
vpxorq ymm11, ymm26, ymm12
vprorq ymm26, ymm7, 49
vprorq ymm25, ymm11, 37
vpxorq ymm9, ymm9, ymm13
vprorq ymm6, ymm6, 28
vprorq ymm13, ymm27, 54
vpxorq ymm12, ymm28, ymm12
vprorq ymm28, ymm9, 2
vmovdqa64 ymm7, ymm13
vprorq ymm27, ymm5, 8
vpternlogq ymm2, ymm31, ymm15, 210
vmovdqa64 ymm15, ymm26
vprorq ymm11, ymm29, 62
vpxorq ymm29, ymm30, ymm10
vprorq ymm30, ymm12, 25
vmovdqa64 ymm5, ymm8
vpternlogq ymm5, ymm22, ymm23, 210
vmovdqa64 ymm12, ymm22
vpternlogq ymm22, ymm23, ymm24, 210
vpternlogq ymm23, ymm24, ymm4, 210
vpternlogq ymm24, ymm4, ymm8, 210
vpternlogq ymm4, ymm8, ymm12, 210
vmovdqa64 ymm9, ymm11
vprorq ymm29, ymm29, 9
vmovdqa64 ymm31, ymm28
vpternlogq ymm9, ymm28, ymm29, 210
vpternlogq ymm7, ymm26, ymm27, 210
vpternlogq ymm26, ymm27, ymm25, 210
vpternlogq ymm27, ymm25, ymm6, 210
vprorq ymm8, ymm14, 23
vpternlogq ymm25, ymm6, ymm13, 210
vpternlogq ymm6, ymm13, ymm15, 210
vpternlogq ymm28, ymm29, ymm30, 210
vpternlogq ymm29, ymm30, ymm8, 210
vpternlogq ymm30, ymm8, ymm11, 210
vpternlogq ymm8, ymm11, ymm31, 210
add rdx, 64
cmp rdx, rcx
jne 20b
vmovdqu64 YMMWORD PTR [rdi], ymm0
vmovdqu64 YMMWORD PTR [rdi+32], ymm1
vmovdqu64 YMMWORD PTR [rdi+64], ymm16
vmovdqu64 YMMWORD PTR [rdi+96], ymm17
vmovdqu64 YMMWORD PTR [rdi+128], ymm18
vmovdqu64 YMMWORD PTR [rdi+160], ymm19
vmovdqu64 YMMWORD PTR [rdi+192], ymm20
vmovdqu64 YMMWORD PTR [rdi+224], ymm2
vmovdqu64 YMMWORD PTR [rdi+256], ymm3
vmovdqu64 YMMWORD PTR [rdi+288], ymm21
vmovdqu64 YMMWORD PTR [rdi+320], ymm5
vmovdqu64 YMMWORD PTR [rdi+352], ymm22
vmovdqu64 YMMWORD PTR [rdi+384], ymm23
vmovdqu64 YMMWORD PTR [rdi+416], ymm24
vmovdqu64 YMMWORD PTR [rdi+448], ymm4
vmovdqu64 YMMWORD PTR [rdi+480], ymm25
vmovdqu64 YMMWORD PTR [rdi+512], ymm6
vmovdqu64 YMMWORD PTR [rdi+544], ymm7
vmovdqu64 YMMWORD PTR [rdi+576], ymm26
vmovdqu64 YMMWORD PTR [rdi+608], ymm27
vmovdqu64 YMMWORD PTR [rdi+640], ymm28
vmovdqu64 YMMWORD PTR [rdi+672], ymm29
vmovdqu64 YMMWORD PTR [rdi+704], ymm30
vmovdqu64 YMMWORD PTR [rdi+736], ymm8
vmovdqu64 YMMWORD PTR [rdi+768], ymm9
ret
.globl vgk_z8
vgk_z8:
vmovdqu64 ymm0, YMMWORD PTR [rdi]
vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
vinserti64x4 zmm0, zmm0, YMMWORD PTR [rsi], 1
vinserti64x4 zmm1, zmm1, YMMWORD PTR [rsi+32], 1
vinserti64x4 zmm16, zmm16, YMMWORD PTR [rsi+64], 1
vinserti64x4 zmm17, zmm17, YMMWORD PTR [rsi+96], 1
vinserti64x4 zmm18, zmm18, YMMWORD PTR [rsi+128], 1
vinserti64x4 zmm19, zmm19, YMMWORD PTR [rsi+160], 1
vinserti64x4 zmm20, zmm20, YMMWORD PTR [rsi+192], 1
vinserti64x4 zmm2, zmm2, YMMWORD PTR [rsi+224], 1
vinserti64x4 zmm3, zmm3, YMMWORD PTR [rsi+256], 1
vinserti64x4 zmm21, zmm21, YMMWORD PTR [rsi+288], 1
vinserti64x4 zmm5, zmm5, YMMWORD PTR [rsi+320], 1
vinserti64x4 zmm22, zmm22, YMMWORD PTR [rsi+352], 1
vinserti64x4 zmm23, zmm23, YMMWORD PTR [rsi+384], 1
vinserti64x4 zmm24, zmm24, YMMWORD PTR [rsi+416], 1
vinserti64x4 zmm4, zmm4, YMMWORD PTR [rsi+448], 1
vinserti64x4 zmm25, zmm25, YMMWORD PTR [rsi+480], 1
vinserti64x4 zmm6, zmm6, YMMWORD PTR [rsi+512], 1
vinserti64x4 zmm7, zmm7, YMMWORD PTR [rsi+544], 1
vinserti64x4 zmm26, zmm26, YMMWORD PTR [rsi+576], 1
vinserti64x4 zmm27, zmm27, YMMWORD PTR [rsi+608], 1
vinserti64x4 zmm28, zmm28, YMMWORD PTR [rsi+640], 1
vinserti64x4 zmm29, zmm29, YMMWORD PTR [rsi+672], 1
vinserti64x4 zmm30, zmm30, YMMWORD PTR [rsi+704], 1
vinserti64x4 zmm8, zmm8, YMMWORD PTR [rsi+736], 1
vinserti64x4 zmm9, zmm9, YMMWORD PTR [rsi+768], 1
20:
vpxorq zmm12, zmm0, zmm19
vpxorq zmm11, zmm16, zmm2
vpxorq zmm10, zmm18, zmm21
vpxorq zmm10, zmm10, zmm4
vpxorq zmm11, zmm11, zmm23
vpternlogq zmm10, zmm27, zmm9, 150
vpxorq zmm15, zmm1, zmm20
vprorq zmm31, zmm10, 63
vpxorq zmm15, zmm15, zmm22
vpxorq zmm14, zmm17, zmm3
vpxorq zmm13, zmm14, zmm24
vpternlogq zmm15, zmm6, zmm29, 150
vprorq zmm14, zmm15, 63
vpxorq zmm14, zmm14, zmm10
vpxorq zmm12, zmm12, zmm5
vpxorq zmm0, zmm0, zmm14
vpternlogq zmm11, zmm7, zmm30, 150
vpxorq zmm10, zmm31, zmm11
vprorq zmm11, zmm11, 63
vpternlogq zmm12, zmm25, zmm28, 150
vpxorq zmm11, zmm11, zmm12
vprorq zmm12, zmm12, 63
vpternlogq zmm13, zmm26, zmm8, 150
vpxorq zmm12, zmm12, zmm13
vpxorq zmm20, zmm20, zmm11
vprorq zmm13, zmm13, 63
vpxorq zmm13, zmm13, zmm15
vpxorq zmm9, zmm9, zmm12
vprorq zmm15, zmm20, 20
vpxorq zmm27, zmm27, zmm12
vpxorq zmm31, zmm26, zmm10
vprorq zmm26, zmm9, 50
vpxorq zmm9, zmm23, zmm13
vmovdqa64 zmm23, zmm15
vprorq zmm9, zmm9, 21
vpxorq zmm18, zmm18, zmm12
vprorq zmm20, zmm31, 43
vpternlogq zmm23, zmm9, zmm20, 210
vpxorq zmm4, zmm4, zmm12
vpxorq zmm12, zmm21, zmm12
vpxorq zmm31, zmm5, zmm14
vpxorq zmm21, zmm30, zmm13
vprorq zmm5, zmm31, 61
vpxorq zmm28, zmm28, zmm14
vpxorq zmm31, zmm17, zmm10
vprorq zmm17, zmm12, 44
vmovdqa64 zmm30, zmm9
vprorq zmm28, zmm28, 46
vpxorq zmm12, zmm6, zmm11
vprorq zmm6, zmm31, 36
vpxorq zmm31, zmm8, zmm10
vpxorq zmm1, zmm1, zmm11
vpternlogq zmm9, zmm20, zmm26, 210
vpternlogq zmm20, zmm26, zmm0, 210
vprorq zmm21, zmm21, 3
vpternlogq zmm26, zmm0, zmm15, 210
vpternlogq zmm0, zmm15, zmm30, 210
vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
vpxorq zmm0, zmm0, zmm15
vprorq zmm15, zmm12, 19
vprorq zmm12, zmm1, 63
vpxorq zmm2, zmm2, zmm13
vmovdqa64 zmm30, zmm15
vpxorq zmm25, zmm25, zmm14
vprorq zmm25, zmm25, 23
vpxorq zmm1, zmm24, zmm10
vprorq zmm24, zmm27, 56
vpternlogq zmm30, zmm21, zmm6, 210
vprorq zmm1, zmm1, 39
vpxorq zmm7, zmm7, zmm13
vprorq zmm27, zmm2, 58
vprorq zmm8, zmm18, 37
vprorq zmm18, zmm7, 49
vpxorq zmm3, zmm3, zmm10
vmovdqa64 zmm2, zmm21
vpxorq zmm22, zmm22, zmm11
vprorq zmm10, zmm22, 54
vpternlogq zmm21, zmm6, zmm17, 210
vpternlogq zmm6, zmm17, zmm5, 210
vpternlogq zmm17, zmm5, zmm15, 210
vpternlogq zmm5, zmm15, zmm2, 210
vmovdqa64 zmm7, zmm10
vpxorq zmm19, zmm19, zmm14
vprorq zmm19, zmm19, 28
vprorq zmm22, zmm31, 8
vmovdqa64 zmm31, zmm27
vpxorq zmm11, zmm29, zmm11
vprorq zmm29, zmm3, 9
vmovdqa64 zmm2, zmm12
vpxorq zmm16, zmm16, zmm13
vpternlogq zmm2, zmm27, zmm1, 210
vpternlogq zmm27, zmm1, zmm24, 210
vpternlogq zmm1, zmm24, zmm28, 210
vpternlogq zmm24, zmm28, zmm12, 210
vprorq zmm3, zmm4, 25
vprorq zmm4, zmm16, 2
vpternlogq zmm7, zmm18, zmm22, 210
vpternlogq zmm28, zmm12, zmm31, 210
vmovdqa64 zmm12, zmm18
vpternlogq zmm18, zmm22, zmm8, 210
vpternlogq zmm22, zmm8, zmm19, 210
vpternlogq zmm8, zmm19, zmm10, 210
vpternlogq zmm19, zmm10, zmm12, 210
vprorq zmm14, zmm11, 62
vmovdqa64 zmm16, zmm14
vpxorq zmm11, zmm26, zmm21
vpternlogq zmm16, zmm4, zmm29, 210
vmovdqa64 zmm10, zmm4
vpternlogq zmm4, zmm29, zmm3, 210
vpternlogq zmm29, zmm3, zmm25, 210
vpxorq zmm31, zmm23, zmm17
vpternlogq zmm3, zmm25, zmm14, 210
vpxorq zmm12, zmm0, zmm6
vpxorq zmm15, zmm31, zmm27
vpternlogq zmm15, zmm19, zmm29, 150
vprorq zmm13, zmm15, 63
vpternlogq zmm25, zmm14, zmm10, 210
vpxorq zmm31, zmm11, zmm28
vpxorq zmm10, zmm9, zmm5
vpternlogq zmm31, zmm22, zmm16, 150
vpxorq zmm14, zmm13, zmm31
vpxorq zmm13, zmm10, zmm1
vpternlogq zmm13, zmm7, zmm3, 150
vprorq zmm11, zmm13, 63
vprorq zmm10, zmm31, 63
vpxorq zmm31, zmm20, zmm30
vpxorq zmm10, zmm10, zmm13
vpxorq zmm13, zmm31, zmm24
vpxorq zmm31, zmm12, zmm2
vpternlogq zmm13, zmm18, zmm25, 150
vpternlogq zmm31, zmm8, zmm4, 150
vprorq zmm12, zmm31, 63
vpxorq zmm11, zmm11, zmm31
vprorq zmm31, zmm13, 63
vpxorq zmm12, zmm12, zmm13
vpxorq zmm13, zmm31, zmm15
vpxorq zmm15, zmm17, zmm11
vpxorq zmm31, zmm1, zmm13
vpxorq zmm0, zmm0, zmm14
vpxorq zmm17, zmm18, zmm10
vpxorq zmm18, zmm16, zmm12
vprorq zmm16, zmm31, 21
vprorq zmm17, zmm17, 43
vprorq zmm15, zmm15, 20
vmovdqa64 zmm1, zmm15
vpternlogq zmm1, zmm16, zmm17, 210
vprorq zmm18, zmm18, 50
vmovdqa64 zmm31, zmm16
vpxorq zmm4, zmm4, zmm14
vpxorq zmm2, zmm2, zmm14
vpternlogq zmm16, zmm17, zmm18, 210
vpternlogq zmm17, zmm18, zmm0, 210
vpternlogq zmm18, zmm0, zmm15, 210
vpxorq zmm20, zmm20, zmm10
vpternlogq zmm0, zmm15, zmm31, 210
vpxorq zmm15, zmm19, zmm11
vprorq zmm19, zmm20, 36
vprorq zmm31, zmm15, 19
vpxorq zmm20, zmm21, zmm12
vprorq zmm20, zmm20, 44
vbroadcasti32x4 zmm15, XMMWORD PTR [rdx+32]
vpxorq zmm0, zmm0, zmm15
vpxorq zmm21, zmm3, zmm13
vprorq zmm21, zmm21, 3
vpxorq zmm3, zmm23, zmm11
vprorq zmm2, zmm2, 61
vpxorq zmm7, zmm7, zmm13
vpxorq zmm6, zmm6, zmm14
vpxorq zmm23, zmm24, zmm10
vpxorq zmm24, zmm22, zmm12
vpxorq zmm15, zmm5, zmm13
vprorq zmm22, zmm15, 58
vpxorq zmm5, zmm25, zmm10
vprorq zmm23, zmm23, 39
vmovdqa64 zmm15, zmm21
vpxorq zmm14, zmm8, zmm14
vprorq zmm8, zmm3, 63
vpxorq zmm27, zmm27, zmm11
vpxorq zmm29, zmm29, zmm11
vmovdqa64 zmm3, zmm31
vprorq zmm24, zmm24, 56
vprorq zmm4, zmm4, 46
vpternlogq zmm3, zmm21, zmm19, 210
vpternlogq zmm21, zmm19, zmm20, 210
vpternlogq zmm19, zmm20, zmm2, 210
vpternlogq zmm20, zmm2, zmm31, 210
vpxorq zmm11, zmm26, zmm12
vprorq zmm26, zmm7, 49
vprorq zmm25, zmm11, 37
vpxorq zmm9, zmm9, zmm13
vprorq zmm6, zmm6, 28
vprorq zmm13, zmm27, 54
vpxorq zmm12, zmm28, zmm12
vprorq zmm28, zmm9, 2
vmovdqa64 zmm7, zmm13
vprorq zmm27, zmm5, 8
vpternlogq zmm2, zmm31, zmm15, 210
vmovdqa64 zmm15, zmm26
vprorq zmm11, zmm29, 62
vpxorq zmm29, zmm30, zmm10
vprorq zmm30, zmm12, 25
vmovdqa64 zmm5, zmm8
vpternlogq zmm5, zmm22, zmm23, 210
vmovdqa64 zmm12, zmm22
vpternlogq zmm22, zmm23, zmm24, 210
vpternlogq zmm23, zmm24, zmm4, 210
vpternlogq zmm24, zmm4, zmm8, 210
vpternlogq zmm4, zmm8, zmm12, 210
vmovdqa64 zmm9, zmm11
vprorq zmm29, zmm29, 9
vmovdqa64 zmm31, zmm28
vpternlogq zmm9, zmm28, zmm29, 210
vpternlogq zmm7, zmm26, zmm27, 210
vpternlogq zmm26, zmm27, zmm25, 210
vpternlogq zmm27, zmm25, zmm6, 210
vprorq zmm8, zmm14, 23
vpternlogq zmm25, zmm6, zmm13, 210
vpternlogq zmm6, zmm13, zmm15, 210
vpternlogq zmm28, zmm29, zmm30, 210
vpternlogq zmm29, zmm30, zmm8, 210
vpternlogq zmm30, zmm8, zmm11, 210
vpternlogq zmm8, zmm11, zmm31, 210
add rdx, 64
cmp rdx, rcx
jne 20b
vmovdqu64 YMMWORD PTR [rdi], ymm0
vmovdqu64 YMMWORD PTR [rdi+32], ymm1
vmovdqu64 YMMWORD PTR [rdi+64], ymm16
vmovdqu64 YMMWORD PTR [rdi+96], ymm17
vmovdqu64 YMMWORD PTR [rdi+128], ymm18
vmovdqu64 YMMWORD PTR [rdi+160], ymm19
vmovdqu64 YMMWORD PTR [rdi+192], ymm20
vmovdqu64 YMMWORD PTR [rdi+224], ymm2
vmovdqu64 YMMWORD PTR [rdi+256], ymm3
vmovdqu64 YMMWORD PTR [rdi+288], ymm21
vmovdqu64 YMMWORD PTR [rdi+320], ymm5
vmovdqu64 YMMWORD PTR [rdi+352], ymm22
vmovdqu64 YMMWORD PTR [rdi+384], ymm23
vmovdqu64 YMMWORD PTR [rdi+416], ymm24
vmovdqu64 YMMWORD PTR [rdi+448], ymm4
vmovdqu64 YMMWORD PTR [rdi+480], ymm25
vmovdqu64 YMMWORD PTR [rdi+512], ymm6
vmovdqu64 YMMWORD PTR [rdi+544], ymm7
vmovdqu64 YMMWORD PTR [rdi+576], ymm26
vmovdqu64 YMMWORD PTR [rdi+608], ymm27
vmovdqu64 YMMWORD PTR [rdi+640], ymm28
vmovdqu64 YMMWORD PTR [rdi+672], ymm29
vmovdqu64 YMMWORD PTR [rdi+704], ymm30
vmovdqu64 YMMWORD PTR [rdi+736], ymm8
vmovdqu64 YMMWORD PTR [rdi+768], ymm9
vextracti64x4 YMMWORD PTR [rsi], zmm0, 1
vextracti64x4 YMMWORD PTR [rsi+32], zmm1, 1
vextracti64x4 YMMWORD PTR [rsi+64], zmm16, 1
vextracti64x4 YMMWORD PTR [rsi+96], zmm17, 1
vextracti64x4 YMMWORD PTR [rsi+128], zmm18, 1
vextracti64x4 YMMWORD PTR [rsi+160], zmm19, 1
vextracti64x4 YMMWORD PTR [rsi+192], zmm20, 1
vextracti64x4 YMMWORD PTR [rsi+224], zmm2, 1
vextracti64x4 YMMWORD PTR [rsi+256], zmm3, 1
vextracti64x4 YMMWORD PTR [rsi+288], zmm21, 1
vextracti64x4 YMMWORD PTR [rsi+320], zmm5, 1
vextracti64x4 YMMWORD PTR [rsi+352], zmm22, 1
vextracti64x4 YMMWORD PTR [rsi+384], zmm23, 1
vextracti64x4 YMMWORD PTR [rsi+416], zmm24, 1
vextracti64x4 YMMWORD PTR [rsi+448], zmm4, 1
vextracti64x4 YMMWORD PTR [rsi+480], zmm25, 1
vextracti64x4 YMMWORD PTR [rsi+512], zmm6, 1
vextracti64x4 YMMWORD PTR [rsi+544], zmm7, 1
vextracti64x4 YMMWORD PTR [rsi+576], zmm26, 1
vextracti64x4 YMMWORD PTR [rsi+608], zmm27, 1
vextracti64x4 YMMWORD PTR [rsi+640], zmm28, 1
vextracti64x4 YMMWORD PTR [rsi+672], zmm29, 1
vextracti64x4 YMMWORD PTR [rsi+704], zmm30, 1
vextracti64x4 YMMWORD PTR [rsi+736], zmm8, 1
vextracti64x4 YMMWORD PTR [rsi+768], zmm9, 1
ret
