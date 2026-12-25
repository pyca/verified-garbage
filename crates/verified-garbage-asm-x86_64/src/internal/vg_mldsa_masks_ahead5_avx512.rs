//! Prototype, unproven.
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_masks_ahead5_avx512() { core::arch::naked_asm!(r#"
	test r9, r9
	jne 1f
	jmp {old}
1:
	mov eax, 254
	kmovw k1, eax
	vpxorq zmm0, zmm0, zmm0
	vpxorq zmm1, zmm1, zmm1
	vpxorq zmm16, zmm16, zmm16
	vpxorq zmm17, zmm17, zmm17
	vpxorq zmm18, zmm18, zmm18
	vpxorq zmm19, zmm19, zmm19
	vpxorq zmm20, zmm20, zmm20
	vpxorq zmm2, zmm2, zmm2
	vpxorq zmm3, zmm3, zmm3
	vpxorq zmm21, zmm21, zmm21
	vpxorq zmm5, zmm5, zmm5
	vpxorq zmm22, zmm22, zmm22
	vpxorq zmm23, zmm23, zmm23
	vpxorq zmm24, zmm24, zmm24
	vpxorq zmm4, zmm4, zmm4
	vpxorq zmm25, zmm25, zmm25
	vpxorq zmm6, zmm6, zmm6
	vpxorq zmm7, zmm7, zmm7
	vpxorq zmm26, zmm26, zmm26
	vpxorq zmm27, zmm27, zmm27
	vpxorq zmm28, zmm28, zmm28
	vpxorq zmm29, zmm29, zmm29
	vpxorq zmm30, zmm30, zmm30
	vpxorq zmm8, zmm8, zmm8
	vpxorq zmm9, zmm9, zmm9
	vpbroadcastq zmm0{{k1}}, QWORD PTR [rdi+0]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [rdi+8]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [rdi+16]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [rdi+24]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [rdi+32]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [rdi+40]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [rdi+48]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [rdi+56]
	mov rax, 0x8000000000000000
	mov [r8], rax
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8]
	mov rax, [rdi+64]
	add rax, 0x1f0000
	mov QWORD PTR [r8], 0
	lea r10, [rax+0]
	mov [r8+8], r10
	lea r10, [rax+1]
	mov [r8+16], r10
	lea r10, [rax+2]
	mov [r8+24], r10
	lea r10, [rax+0]
	mov [r8+32], r10
	lea r10, [rax+3]
	mov [r8+40], r10
	lea r10, [rax+4]
	mov [r8+48], r10
	lea r10, [rax+0]
	mov [r8+56], r10
	vmovdqu64 zmm3, ZMMWORD PTR [r8]
	mov rdi, rdx
	vmovq xmm10, QWORD PTR [rsi+0]
	vpxorq zmm0, zmm0, zmm10
	vmovq xmm10, QWORD PTR [rsi+8]
	vpxorq zmm1, zmm1, zmm10
	vmovq xmm10, QWORD PTR [rsi+16]
	vpxorq zmm16, zmm16, zmm10
	vmovq xmm10, QWORD PTR [rsi+24]
	vpxorq zmm17, zmm17, zmm10
	vmovq xmm10, QWORD PTR [rsi+32]
	vpxorq zmm18, zmm18, zmm10
	vmovq xmm10, QWORD PTR [rsi+40]
	vpxorq zmm19, zmm19, zmm10
	vmovq xmm10, QWORD PTR [rsi+48]
	vpxorq zmm20, zmm20, zmm10
	vmovq xmm10, QWORD PTR [rsi+56]
	vpxorq zmm2, zmm2, zmm10
	vmovq xmm10, QWORD PTR [rsi+64]
	vpxorq zmm3, zmm3, zmm10
	vmovq xmm10, QWORD PTR [rsi+72]
	vpxorq zmm21, zmm21, zmm10
	vmovq xmm10, QWORD PTR [rsi+80]
	vpxorq zmm5, zmm5, zmm10
	vmovq xmm10, QWORD PTR [rsi+88]
	vpxorq zmm22, zmm22, zmm10
	vmovq xmm10, QWORD PTR [rsi+96]
	vpxorq zmm23, zmm23, zmm10
	vmovq xmm10, QWORD PTR [rsi+104]
	vpxorq zmm24, zmm24, zmm10
	vmovq xmm10, QWORD PTR [rsi+112]
	vpxorq zmm4, zmm4, zmm10
	vmovq xmm10, QWORD PTR [rsi+120]
	vpxorq zmm25, zmm25, zmm10
	vmovq xmm10, QWORD PTR [rsi+128]
	vpxorq zmm6, zmm6, zmm10
	add rsi, 136
	lea rdx, [rip+{rc}]
	mov rax, -1536
21:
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
	vmovdqu32 zmm15, ZMMWORD PTR [rdx+rax*1+1536]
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
	vmovdqu32 zmm15, ZMMWORD PTR [rdx+rax*1+1600]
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
	add rax, 128
	jne 21b
	vpunpcklqdq zmm10, zmm0, zmm1
	vpunpcklqdq zmm11, zmm16, zmm17
	vpunpcklqdq zmm12, zmm18, zmm19
	vpunpcklqdq zmm13, zmm20, zmm2
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+1360], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+3400], zmm31
	vpunpckhqdq zmm10, zmm0, zmm1
	vpunpckhqdq zmm11, zmm16, zmm17
	vpunpckhqdq zmm12, zmm18, zmm19
	vpunpckhqdq zmm13, zmm20, zmm2
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [rdi+680], zmm31
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+2720], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2040], zmm31
	vpunpcklqdq zmm10, zmm3, zmm21
	vpunpcklqdq zmm11, zmm5, zmm22
	vpunpcklqdq zmm12, zmm23, zmm24
	vpunpcklqdq zmm13, zmm4, zmm25
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+1424], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+3464], zmm31
	vpunpckhqdq zmm10, zmm3, zmm21
	vpunpckhqdq zmm11, zmm5, zmm22
	vpunpckhqdq zmm12, zmm23, zmm24
	vpunpckhqdq zmm13, zmm4, zmm25
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [rdi+744], zmm31
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+2784], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2104], zmm31
	vpunpcklqdq zmm10, zmm21, zmm5
	vpunpcklqdq zmm11, zmm22, zmm23
	vpunpcklqdq zmm12, zmm24, zmm4
	vpunpcklqdq zmm13, zmm25, zmm6
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+1432], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+3472], zmm31
	vpunpckhqdq zmm10, zmm21, zmm5
	vpunpckhqdq zmm11, zmm22, zmm23
	vpunpckhqdq zmm12, zmm24, zmm4
	vpunpckhqdq zmm13, zmm25, zmm6
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [rdi+752], zmm31
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+2792], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2112], zmm31
	vextracti64x4 YMMWORD PTR [r8+0], zmm0, 1
	vextracti64x4 YMMWORD PTR [r8+32], zmm1, 1
	vextracti64x4 YMMWORD PTR [r8+64], zmm16, 1
	vextracti64x4 YMMWORD PTR [r8+96], zmm17, 1
	vextracti64x4 YMMWORD PTR [r8+128], zmm18, 1
	vextracti64x4 YMMWORD PTR [r8+160], zmm19, 1
	vextracti64x4 YMMWORD PTR [r8+192], zmm20, 1
	vextracti64x4 YMMWORD PTR [r8+224], zmm2, 1
	vextracti64x4 YMMWORD PTR [r8+256], zmm3, 1
	vextracti64x4 YMMWORD PTR [r8+288], zmm21, 1
	vextracti64x4 YMMWORD PTR [r8+320], zmm5, 1
	vextracti64x4 YMMWORD PTR [r8+352], zmm22, 1
	vextracti64x4 YMMWORD PTR [r8+384], zmm23, 1
	vextracti64x4 YMMWORD PTR [r8+416], zmm24, 1
	vextracti64x4 YMMWORD PTR [r8+448], zmm4, 1
	vextracti64x4 YMMWORD PTR [r8+480], zmm25, 1
	vextracti64x4 YMMWORD PTR [r8+512], zmm6, 1
	vextracti64x4 YMMWORD PTR [r8+544], zmm7, 1
	vextracti64x4 YMMWORD PTR [r8+576], zmm26, 1
	vextracti64x4 YMMWORD PTR [r8+608], zmm27, 1
	vextracti64x4 YMMWORD PTR [r8+640], zmm28, 1
	vextracti64x4 YMMWORD PTR [r8+672], zmm29, 1
	vextracti64x4 YMMWORD PTR [r8+704], zmm30, 1
	vextracti64x4 YMMWORD PTR [r8+736], zmm8, 1
	vextracti64x4 YMMWORD PTR [r8+768], zmm9, 1
	lea r9, [rdi+816]
	lea r10, [rdi+1496]
	lea r11, [rdi+2176]
	call 5f
	call 5f
	call 5f
	vmovdqu64 YMMWORD PTR [r8+800], ymm0
	vmovdqu64 YMMWORD PTR [r8+832], ymm1
	vmovdqu64 YMMWORD PTR [r8+864], ymm16
	vmovdqu64 YMMWORD PTR [r8+896], ymm17
	vmovdqu64 YMMWORD PTR [r8+928], ymm18
	vmovdqu64 YMMWORD PTR [r8+960], ymm19
	vmovdqu64 YMMWORD PTR [r8+992], ymm20
	vmovdqu64 YMMWORD PTR [r8+1024], ymm2
	vmovdqu64 YMMWORD PTR [r8+1056], ymm3
	vmovdqu64 YMMWORD PTR [r8+1088], ymm21
	vmovdqu64 YMMWORD PTR [r8+1120], ymm5
	vmovdqu64 YMMWORD PTR [r8+1152], ymm22
	vmovdqu64 YMMWORD PTR [r8+1184], ymm23
	vmovdqu64 YMMWORD PTR [r8+1216], ymm24
	vmovdqu64 YMMWORD PTR [r8+1248], ymm4
	vmovdqu64 YMMWORD PTR [r8+1280], ymm25
	vmovdqu64 YMMWORD PTR [r8+1312], ymm6
	vmovdqu64 YMMWORD PTR [r8+1344], ymm7
	vmovdqu64 YMMWORD PTR [r8+1376], ymm26
	vmovdqu64 YMMWORD PTR [r8+1408], ymm27
	vmovdqu64 YMMWORD PTR [r8+1440], ymm28
	vmovdqu64 YMMWORD PTR [r8+1472], ymm29
	vmovdqu64 YMMWORD PTR [r8+1504], ymm30
	vmovdqu64 YMMWORD PTR [r8+1536], ymm8
	vmovdqu64 YMMWORD PTR [r8+1568], ymm9
	mov eax, 6
	kmovw k1, eax
	mov eax, 8
	kmovw k2, eax
	vmovdqu64 ymm0{{k1}}, YMMWORD PTR [r8+0]
	vmovdqu64 ymm1{{k1}}, YMMWORD PTR [r8+32]
	vmovdqu64 ymm16{{k1}}, YMMWORD PTR [r8+64]
	vmovdqu64 ymm17{{k1}}, YMMWORD PTR [r8+96]
	vmovdqu64 ymm18{{k1}}, YMMWORD PTR [r8+128]
	vmovdqu64 ymm19{{k1}}, YMMWORD PTR [r8+160]
	vmovdqu64 ymm20{{k1}}, YMMWORD PTR [r8+192]
	vmovdqu64 ymm2{{k1}}, YMMWORD PTR [r8+224]
	vmovdqu64 ymm3{{k1}}, YMMWORD PTR [r8+256]
	vmovdqu64 ymm21{{k1}}, YMMWORD PTR [r8+288]
	vmovdqu64 ymm5{{k1}}, YMMWORD PTR [r8+320]
	vmovdqu64 ymm22{{k1}}, YMMWORD PTR [r8+352]
	vmovdqu64 ymm23{{k1}}, YMMWORD PTR [r8+384]
	vmovdqu64 ymm24{{k1}}, YMMWORD PTR [r8+416]
	vmovdqu64 ymm4{{k1}}, YMMWORD PTR [r8+448]
	vmovdqu64 ymm25{{k1}}, YMMWORD PTR [r8+480]
	vmovdqu64 ymm6{{k1}}, YMMWORD PTR [r8+512]
	vmovdqu64 ymm7{{k1}}, YMMWORD PTR [r8+544]
	vmovdqu64 ymm26{{k1}}, YMMWORD PTR [r8+576]
	vmovdqu64 ymm27{{k1}}, YMMWORD PTR [r8+608]
	vmovdqu64 ymm28{{k1}}, YMMWORD PTR [r8+640]
	vmovdqu64 ymm29{{k1}}, YMMWORD PTR [r8+672]
	vmovdqu64 ymm30{{k1}}, YMMWORD PTR [r8+704]
	vmovdqu64 ymm8{{k1}}, YMMWORD PTR [r8+736]
	vmovdqu64 ymm9{{k1}}, YMMWORD PTR [r8+768]
	lea r9, [rdi+2856]
	lea r10, [rdi+3536]
	call 5f
	vpbroadcastq ymm0{{k2}}, QWORD PTR [r8+808]
	vpbroadcastq ymm1{{k2}}, QWORD PTR [r8+840]
	vpbroadcastq ymm16{{k2}}, QWORD PTR [r8+872]
	vpbroadcastq ymm17{{k2}}, QWORD PTR [r8+904]
	vpbroadcastq ymm18{{k2}}, QWORD PTR [r8+936]
	vpbroadcastq ymm19{{k2}}, QWORD PTR [r8+968]
	vpbroadcastq ymm20{{k2}}, QWORD PTR [r8+1000]
	vpbroadcastq ymm2{{k2}}, QWORD PTR [r8+1032]
	vpbroadcastq ymm3{{k2}}, QWORD PTR [r8+1064]
	vpbroadcastq ymm21{{k2}}, QWORD PTR [r8+1096]
	vpbroadcastq ymm5{{k2}}, QWORD PTR [r8+1128]
	vpbroadcastq ymm22{{k2}}, QWORD PTR [r8+1160]
	vpbroadcastq ymm23{{k2}}, QWORD PTR [r8+1192]
	vpbroadcastq ymm24{{k2}}, QWORD PTR [r8+1224]
	vpbroadcastq ymm4{{k2}}, QWORD PTR [r8+1256]
	vpbroadcastq ymm25{{k2}}, QWORD PTR [r8+1288]
	vpbroadcastq ymm6{{k2}}, QWORD PTR [r8+1320]
	vpbroadcastq ymm7{{k2}}, QWORD PTR [r8+1352]
	vpbroadcastq ymm26{{k2}}, QWORD PTR [r8+1384]
	vpbroadcastq ymm27{{k2}}, QWORD PTR [r8+1416]
	vpbroadcastq ymm28{{k2}}, QWORD PTR [r8+1448]
	vpbroadcastq ymm29{{k2}}, QWORD PTR [r8+1480]
	vpbroadcastq ymm30{{k2}}, QWORD PTR [r8+1512]
	vpbroadcastq ymm8{{k2}}, QWORD PTR [r8+1544]
	vpbroadcastq ymm9{{k2}}, QWORD PTR [r8+1576]
	lea r11, [rdi+1224]
	call 5f
	vpbroadcastq ymm0{{k2}}, QWORD PTR [r8+816]
	vpbroadcastq ymm1{{k2}}, QWORD PTR [r8+848]
	vpbroadcastq ymm16{{k2}}, QWORD PTR [r8+880]
	vpbroadcastq ymm17{{k2}}, QWORD PTR [r8+912]
	vpbroadcastq ymm18{{k2}}, QWORD PTR [r8+944]
	vpbroadcastq ymm19{{k2}}, QWORD PTR [r8+976]
	vpbroadcastq ymm20{{k2}}, QWORD PTR [r8+1008]
	vpbroadcastq ymm2{{k2}}, QWORD PTR [r8+1040]
	vpbroadcastq ymm3{{k2}}, QWORD PTR [r8+1072]
	vpbroadcastq ymm21{{k2}}, QWORD PTR [r8+1104]
	vpbroadcastq ymm5{{k2}}, QWORD PTR [r8+1136]
	vpbroadcastq ymm22{{k2}}, QWORD PTR [r8+1168]
	vpbroadcastq ymm23{{k2}}, QWORD PTR [r8+1200]
	vpbroadcastq ymm24{{k2}}, QWORD PTR [r8+1232]
	vpbroadcastq ymm4{{k2}}, QWORD PTR [r8+1264]
	vpbroadcastq ymm25{{k2}}, QWORD PTR [r8+1296]
	vpbroadcastq ymm6{{k2}}, QWORD PTR [r8+1328]
	vpbroadcastq ymm7{{k2}}, QWORD PTR [r8+1360]
	vpbroadcastq ymm26{{k2}}, QWORD PTR [r8+1392]
	vpbroadcastq ymm27{{k2}}, QWORD PTR [r8+1424]
	vpbroadcastq ymm28{{k2}}, QWORD PTR [r8+1456]
	vpbroadcastq ymm29{{k2}}, QWORD PTR [r8+1488]
	vpbroadcastq ymm30{{k2}}, QWORD PTR [r8+1520]
	vpbroadcastq ymm8{{k2}}, QWORD PTR [r8+1552]
	vpbroadcastq ymm9{{k2}}, QWORD PTR [r8+1584]
	lea r11, [rdi+1904]
	call 5f
	vmovq QWORD PTR [rcx+0], xmm0
	vmovq QWORD PTR [rcx+8], xmm1
	vmovq QWORD PTR [rcx+16], xmm16
	vmovq QWORD PTR [rcx+24], xmm17
	vmovq QWORD PTR [rcx+32], xmm18
	vmovq QWORD PTR [rcx+40], xmm19
	vmovq QWORD PTR [rcx+48], xmm20
	vmovq QWORD PTR [rcx+56], xmm2
	vmovq QWORD PTR [rcx+64], xmm3
	vmovq QWORD PTR [rcx+72], xmm21
	vmovq QWORD PTR [rcx+80], xmm5
	vmovq QWORD PTR [rcx+88], xmm22
	vmovq QWORD PTR [rcx+96], xmm23
	vmovq QWORD PTR [rcx+104], xmm24
	vmovq QWORD PTR [rcx+112], xmm4
	vmovq QWORD PTR [rcx+120], xmm25
	vmovq QWORD PTR [rcx+128], xmm6
	vmovq QWORD PTR [rcx+136], xmm7
	vmovq QWORD PTR [rcx+144], xmm26
	vmovq QWORD PTR [rcx+152], xmm27
	vmovq QWORD PTR [rcx+160], xmm28
	vmovq QWORD PTR [rcx+168], xmm29
	vmovq QWORD PTR [rcx+176], xmm30
	vmovq QWORD PTR [rcx+184], xmm8
	vmovq QWORD PTR [rcx+192], xmm9
	mov eax, 14
	kmovw k1, eax
	mov eax, 1
	kmovw k2, eax
	vmovdqa64 ymm20{{k1}}{{z}}, ymm20
	vmovdqa64 ymm2{{k1}}{{z}}, ymm2
	vmovdqa64 ymm3{{k1}}{{z}}, ymm3
	vmovdqa64 ymm21{{k1}}{{z}}, ymm21
	vmovdqa64 ymm5{{k1}}{{z}}, ymm5
	vmovdqa64 ymm22{{k1}}{{z}}, ymm22
	vmovdqa64 ymm23{{k1}}{{z}}, ymm23
	vmovdqa64 ymm24{{k1}}{{z}}, ymm24
	vmovdqa64 ymm4{{k1}}{{z}}, ymm4
	vmovdqa64 ymm25{{k1}}{{z}}, ymm25
	vmovdqa64 ymm6{{k1}}{{z}}, ymm6
	vmovdqa64 ymm7{{k1}}{{z}}, ymm7
	vmovdqa64 ymm26{{k1}}{{z}}, ymm26
	vmovdqa64 ymm27{{k1}}{{z}}, ymm27
	vmovdqa64 ymm28{{k1}}{{z}}, ymm28
	vmovdqa64 ymm29{{k1}}{{z}}, ymm29
	vmovdqa64 ymm30{{k1}}{{z}}, ymm30
	vmovdqa64 ymm8{{k1}}{{z}}, ymm8
	vmovdqa64 ymm9{{k1}}{{z}}, ymm9
	mov eax, 31
	vpbroadcastq ymm20{{k2}}, rax
	mov rax, 0x8000000000000000
	vpbroadcastq ymm6{{k2}}, rax
	lea r11, [r8+1600]
	call 7f
	vmovq QWORD PTR [rdi+0], xmm0
	vmovq QWORD PTR [rdi+8], xmm1
	vmovq QWORD PTR [rdi+16], xmm16
	vmovq QWORD PTR [rdi+24], xmm17
	vmovq QWORD PTR [rdi+32], xmm18
	vmovq QWORD PTR [rdi+40], xmm19
	vmovq QWORD PTR [rdi+48], xmm20
	vmovq QWORD PTR [rdi+56], xmm2
	vmovq QWORD PTR [rdi+64], xmm3
	vmovq QWORD PTR [rdi+72], xmm21
	vmovq QWORD PTR [rdi+80], xmm5
	vmovq QWORD PTR [rdi+88], xmm22
	vmovq QWORD PTR [rdi+96], xmm23
	vmovq QWORD PTR [rdi+104], xmm24
	vmovq QWORD PTR [rdi+112], xmm4
	vmovq QWORD PTR [rdi+120], xmm25
	vmovq QWORD PTR [rdi+128], xmm6
	vmovq QWORD PTR [rdi+136], xmm7
	vmovq QWORD PTR [rdi+144], xmm26
	vmovq QWORD PTR [rdi+152], xmm27
	vmovq QWORD PTR [rdi+160], xmm28
	vmovq QWORD PTR [rdi+168], xmm29
	vmovq QWORD PTR [rdi+176], xmm30
	vmovq QWORD PTR [rdi+184], xmm8
	vmovq QWORD PTR [rdi+192], xmm9
	vzeroupper
	ret
	.p2align 6
5:
	vmovq xmm10, QWORD PTR [rsi+0]
	vpxorq ymm0, ymm0, ymm10
	vmovq xmm10, QWORD PTR [rsi+8]
	vpxorq ymm1, ymm1, ymm10
	vmovq xmm10, QWORD PTR [rsi+16]
	vpxorq ymm16, ymm16, ymm10
	vmovq xmm10, QWORD PTR [rsi+24]
	vpxorq ymm17, ymm17, ymm10
	vmovq xmm10, QWORD PTR [rsi+32]
	vpxorq ymm18, ymm18, ymm10
	vmovq xmm10, QWORD PTR [rsi+40]
	vpxorq ymm19, ymm19, ymm10
	vmovq xmm10, QWORD PTR [rsi+48]
	vpxorq ymm20, ymm20, ymm10
	vmovq xmm10, QWORD PTR [rsi+56]
	vpxorq ymm2, ymm2, ymm10
	vmovq xmm10, QWORD PTR [rsi+64]
	vpxorq ymm3, ymm3, ymm10
	vmovq xmm10, QWORD PTR [rsi+72]
	vpxorq ymm21, ymm21, ymm10
	vmovq xmm10, QWORD PTR [rsi+80]
	vpxorq ymm5, ymm5, ymm10
	vmovq xmm10, QWORD PTR [rsi+88]
	vpxorq ymm22, ymm22, ymm10
	vmovq xmm10, QWORD PTR [rsi+96]
	vpxorq ymm23, ymm23, ymm10
	vmovq xmm10, QWORD PTR [rsi+104]
	vpxorq ymm24, ymm24, ymm10
	vmovq xmm10, QWORD PTR [rsi+112]
	vpxorq ymm4, ymm4, ymm10
	vmovq xmm10, QWORD PTR [rsi+120]
	vpxorq ymm25, ymm25, ymm10
	vmovq xmm10, QWORD PTR [rsi+128]
	vpxorq ymm6, ymm6, ymm10
	add rsi, 136
7:
	lea rdx, [rip+{rc}]
	mov rax, -1536
22:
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
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1536]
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
	vmovdqu ymm15, YMMWORD PTR [rdx+rax*1+1600]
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
	add rax, 128
	jne 22b
	vinserti64x4 zmm10, zmm0, ymm16, 1
	vinserti64x4 zmm11, zmm1, ymm17, 1
	vinserti64x4 zmm12, zmm18, ymm20, 1
	vinserti64x4 zmm13, zmm19, ymm2, 1
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpckhqdq zmm12, zmm12, zmm13
	vshufi64x2 zmm11, zmm10, zmm12, 0x88
	vmovdqu64 ZMMWORD PTR [r9+0], zmm11
	vshufi64x2 zmm11, zmm14, zmm15, 0xDD
	vmovdqu64 ZMMWORD PTR [r10+0], zmm11
	vshufi64x2 zmm11, zmm10, zmm12, 0xDD
	vmovdqu64 ZMMWORD PTR [r11+0], zmm11
	vinserti64x4 zmm10, zmm3, ymm5, 1
	vinserti64x4 zmm11, zmm21, ymm22, 1
	vinserti64x4 zmm12, zmm23, ymm4, 1
	vinserti64x4 zmm13, zmm24, ymm25, 1
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpckhqdq zmm12, zmm12, zmm13
	vshufi64x2 zmm11, zmm10, zmm12, 0x88
	vmovdqu64 ZMMWORD PTR [r9+64], zmm11
	vshufi64x2 zmm11, zmm14, zmm15, 0xDD
	vmovdqu64 ZMMWORD PTR [r10+64], zmm11
	vshufi64x2 zmm11, zmm10, zmm12, 0xDD
	vmovdqu64 ZMMWORD PTR [r11+64], zmm11
	vinserti64x4 zmm10, zmm21, ymm22, 1
	vinserti64x4 zmm11, zmm5, ymm23, 1
	vinserti64x4 zmm12, zmm24, ymm25, 1
	vinserti64x4 zmm13, zmm4, ymm6, 1
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpckhqdq zmm12, zmm12, zmm13
	vshufi64x2 zmm11, zmm10, zmm12, 0x88
	vmovdqu64 ZMMWORD PTR [r9+72], zmm11
	vshufi64x2 zmm11, zmm14, zmm15, 0xDD
	vmovdqu64 ZMMWORD PTR [r10+72], zmm11
	vshufi64x2 zmm11, zmm10, zmm12, 0xDD
	vmovdqu64 ZMMWORD PTR [r11+72], zmm11
	add r9, 136
	add r10, 136
	add r11, 136
	ret
"#, rc = sym crate::consts::VG_KECCAK_RC_X8, old = sym old) }
#[unsafe(naked)]
unsafe extern "sysv64" fn old() {
    core::arch::naked_asm!(
        r#".base64 "TYXJ"
jne 20f
.base64 "QbkFAAAA"
call {vg_mldsa_masks_ahead8_avx512}
jmp 21f
20:
.base64 "SYmYQAkAAE2JoEgJAABNiahQCQAATYmwWAkAAEyJw0mJzEmJ9UmJ1kG5AwAAAA=="
call {vg_mldsa_masks_ahead8_avx512}
.base64 "SInfTYnrSYHDmAEAAE2J8EmBwJgBAABi8f4obwdi8f4ob08BYuH+KG9HAmLh/ihvTwNi4f4ob1cEYuH+KG9fBWLh/ihvZwZi8f4ob1cHYvH+KG9fCGLh/ihvbwli8f4ob28KYuH+KG93C2Lh/ihvfwxiYf4ob0cNYvH+KG9nDmJh/ihvTw9i8f4ob3cQYvH+KG9/EWJh/ihvVxJiYf4ob18TYmH+KG9nFGJh/ihvbxViYf4ob3cWYnH+KG9HF2Jx/ihvTxhIgccYAwAAQboEAAAA"
22:
.base64 "xEF6fhNi0f1I78LEQXp+Uwhi0fVI78rEQXp+UxBiwf1A78LEQXp+UxhiwfVA78rEQXp+UyBiwe1A79LEQXp+UyhiweVA79rEQXp+UzBiwd1A7+LEQXp+Uzhi0e1I79LEQXp+U0Bi0eVI79rEQXp+U0hiwdVA7+rEQXp+U1Bi0dVI7+rEQXp+U1hiwc1A7/LEQXp+U2BiwcVA7/rEQXp+U2hiQb1A78LEQXp+U3Bi0d1I7+LEQXp+U3hiQbVA78rEQXp+k4AAAABi0c1I7/I="
lea rdx, [rip + {VG_KECCAK_RC_X8}]
.base64 "SMfAAPr//w=="
23:
.base64 "YjH9KG/xYnH9KG/pYhPlKCXwlmIx/Shv4mJz1SAl5JZicf0ob9Bic+UgJdWWYjH9KG/YYjPtKCXflmITxSgl3pZi0YUgcsM/YjPdICXulmITtSAl1JZig60oJfeWYhPNKCXtlmKTrSgl95ZiU6UgJeGWYoOtKCXnlmIDrSgl75Zik60oJc+WYtGFIHLEP2KTpSgl35ZiU60gJfCWYhOlKCXHlmLRrShywj9iw40oJdKWYoOlKCXPlmIDpSgl15ZiA6UoJceWYtGlKHLGP2JDlSgl85ZiU40oJcqWYsOVKCXDlmLRhSByxT9iA50oJeeWYgOdKCXPlmKTnSglx5Zig50oJd+WYpOdKCXvlmKxnShyxBRiw5UoJfuWYrGFIHLGNmKR3SBywiti0a0gcsEyYrG1KHLHFWLDjSgl6pZi8c0gcsYTYvHVKHLFPWLTjSgl4pZiwf0ob/xisc0ocsEkYkONKCXalmLxjShywT9ikfUocsAnYqO1KCX80mKx9SByxSxikdUgcsYDYtOVKCX7lmLTlSgl05Zikb0gcsM4YvGlIHLCOmKRlShyxT7Ffm+8AgAGAABi0f0ob9FiE90gJcrSYjH9KG/dYiH9KG/2YmPVICX20mKjzSgl6dJi8/UgJfXSYqPVKCXO0mLTzSAl69JiUf0ob9li0c0gcsAIYrG9KHLCJWLjrSAl4NJikZ0gcsQuYrHlIHLDHGLx7SByxzFiQ/0oJdTSYpH9KG//YvGVIHLDCWLznSglwtJi0f0ob9ZiEf0ob9Ni8eUocsQZYvOlICXR0mID9Sgl2NJik70gJczSYnPVKCXZlmKRtSBywRdi0f0o78disd0ocsACYsH9KG/FYkOdICXG0mJDjSgl4tJiMf0ob9Jicf0ob/RiEf0ob+JiE9UgJeSWYrPtICX+0mLDzSAl0NJio70oJfPSYhPlICXH0mLDhSAl2tJig90oJcXSYvOVICXj0mID5Sgl6dJiM80gJeCWYtO1ICXd0mJx/Shv0GLRhSByxD9iQ5UoJc7SYjH9KG/vYhP1ICXrlmJzxSgl25Zi0Y0ocsM/YnPNKCXSlmIT5SAl7ZZic70oJdSWYsOtKCXOlmLDrSgl/pZiw60oJd6WYkOtKCXulmJDrSgl3pZiMf0ob/RiE40gJfCWYgOlKCX3lmIT7SAl8ZZi0a0ocsI/YsONKCXClmIDpSglz5Zig6UoJdeWYoOlKCXnlmIDpSglx5Zi0aUocsY/YtOVKCXblmKRhSByxT5iw40oJfKWYtGVIHLFP2KTnSgl9ZZik50oJcWWYkONKCXilmLDjSgl6pZiQ40oJdKWYrGtKHLDE2Kx5SByxCRisd0gcsUsYvHVIHLDA2KTnSgl5ZZik50oJdWWYvHtKHLCPcV+b7wCQAYAAGITnSglxZZisZ0ocsc/YrGVIHLBFGKx9SBywiti8d0ocsQuYtOVKCXLlmKx7SBywDJi8f0gcsEVYtOVKCXrlmLR/Shv2mKz1SAl29JikcUgcsAnYrG9IHLGOGLxzSByxTpisf0ob+hikY0ocsM2YpH9KG/NYrP9ICXJ0mKj9SAlwtJiU5UoJcuWYuPtICXI0mLTlSgl+5Zig/0oJdXSYvOVICXF0mIx/Shv7WLR/Shv7GLxzShyxhxikZUgcsYJYpGNIHLEGWLRnSBywQJikaUgcsEIYpG1IHLCJWLxrSByxzFi0f0o78dis80gJe/SYjH9KG/eYoPFICXw0mLjvSAl/NJiQ90oJcTSYtOdKCXj0mKj5SAl7NJi490gJdrSYhH9KG/PYhH9KG/kYsPtKCXi0mIR/Shv2mLR/Shv/mKTrSAl+9JiA6UgJdHSYtG9KHLAF2ITnSAlzdJiA5UgJebSYmO1ICXe0mJDjSAl6NJiA70oJffSYtOtKCXV0mJDzSglztJi040oJfPSYlOFICXE0kgFgAAAAA=="
jne 23b
.base64 "YjH9SG/4YlN9SEPXRGIx/Uhv+WJTdUhD30RiMf1Ib/JiMf1Ib/xiUw1IQ+dEYjH9SG/zYnMNSEPqRGJRrUhs82JRrUht02JRnUhs/WJRnUht3WJTDUhD591iUf5If6BQBQAAYlMtSEPjiGJR/kh/oKgCAABiUy1IQ+PdYlH+SH+g+AcAAGJzZUhD1URiMf1Ib/ViMf1Ib/5iUw1IQ99EYjH9SG/3YnMNSEPkRGIR/Uhv8GIR/Uhv+WJTDUhD70RiUa1IbPNiUa1IbdNiUZ1IbP1iUZ1Ibd1iUw1IQ+fdYlH+SH+gkAUAAGJTLUhD44hiUf5If6DoAgAAYlMtSEPj3WJR/kh/oDgIAABiMf1Ib/ViMf1Ib/5iUw1IQ9dEYjH9SG//YlNVSEPfRGIR/Uhv8GIR/Uhv+WJTDUhD50Ric11IQ+5EYlGtSGzzYlGtSG3TYlGdSGz9YlGdSG3dYlMNSEPn3WJR/kh/oJgFAABiUy1IQ+OIYlH+SH+g8AIAAGJTLUhD491iUf5If2AhSYHAiAAAAEmBw4gAAABJg+oBSYP6Ag=="
je 24f
jmp 25f
24:
.base64 "SYHA6AYAALgBAAAAxfiSyGJx/ihvF2LyrUlkwGJx/ihvVwFi8q1JZMlicf4ob1cCYqKtSWTAYnH+KG9XA2KirUlkyWJx/ihvVwRioq1JZNJicf4ob1cFYqKtSWTbYnH+KG9XBmKirUlk5GJx/ihvVwdi8q1JZNJicf4ob1cIYvKtSWTbYnH+KG9XCWKirUlk7WJx/ihvVwpi8q1JZO1icf4ob1cLYqKtSWT2YnH+KG9XDGKirUlk/2Jx/ihvVw1iAq1JZMBicf4ob1cOYvKtSWTkYnH+KG9XD2ICrUlkyWJx/ihvVxBi8q1JZPZicf4ob1cRYvKtSWT/YnH+KG9XEmICrUlk0mJx/ihvVxNiAq1JZNticf4ob1cUYgKtSWTkYnH+KG9XFWICrUlk7WJx/ihvVxZiAq1JZPZicf4ob1cXYlKtSWTAYnH+KG9XGGJSrUlkyQ=="
25:
.base64 "TYXS"
jne 22b
.base64 "YnH9SG/QxEF51hQkYnH9SG/RxEF51lQkCGIx/Uhv0MRBedZUJBBiMf1Ib9HEQXnWVCQYYjH9SG/SxEF51lQkIGIx/Uhv08RBedZUJChiMf1Ib9TEQXnWVCQwYnH9SG/SxEF51lQkOGJx/Uhv08RBedZUJEBiMf1Ib9XEQXnWVCRIYnH9SG/VxEF51lQkUGIx/Uhv1sRBedZUJFhiMf1Ib9fEQXnWVCRgYhH9SG/QxEF51lQkaGJx/Uhv1MRBedZUJHBiEf1Ib9HEQXnWVCR4YnH9SG/WxEF51pQkgAAAAGJx/Uhv18RBedaUJIgAAABiEf1Ib9LEQXnWlCSQAAAAYhH9SG/TxEF51pQkmAAAAGIR/Uhv1MRBedaUJKAAAABiEf1Ib9XEQXnWlCSoAAAAYhH9SG/WxEF51pQksAAAAGJR/Uhv0MRBedaUJLgAAABiUf1Ib9HEQXnWlCTAAAAAxfh3SInaSIuaQAkAAEyLokgJAABMi6pQCQAATIuyWAkAAA=="
21:
.base64 "ww=="
.p2align 6"#,
        vg_mldsa_masks_ahead8_avx512 = sym crate::mldsa65::vg_mldsa_masks_ahead8_avx512::vg_mldsa_masks_ahead8_avx512,
        VG_KECCAK_RC_X8 = sym crate::consts::VG_KECCAK_RC_X8,
    )
}
