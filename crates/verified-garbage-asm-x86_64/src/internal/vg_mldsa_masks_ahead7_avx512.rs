//! Prototype, unproven.
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_masks_ahead7_avx512() { core::arch::naked_asm!(r#"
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
	mov QWORD PTR [r8], 0
	lea r10, [rax+0]
	mov [r8+8], r10
	lea r10, [rax+2]
	mov [r8+16], r10
	lea r10, [rax+4]
	mov [r8+24], r10
	lea r10, [rax+1]
	mov [r8+32], r10
	lea r10, [rax+3]
	mov [r8+40], r10
	lea r10, [rax+5]
	mov [r8+48], r10
	lea r10, [rax+6]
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
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+1360], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2040], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4080], zmm31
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
	vmovdqu64 ZMMWORD PTR [rdi+3400], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4760], zmm31
	vpunpcklqdq zmm10, zmm3, zmm21
	vpunpcklqdq zmm11, zmm5, zmm22
	vpunpcklqdq zmm12, zmm23, zmm24
	vpunpcklqdq zmm13, zmm4, zmm25
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+1424], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2104], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4144], zmm31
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
	vmovdqu64 ZMMWORD PTR [rdi+3464], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4824], zmm31
	vpunpcklqdq zmm10, zmm21, zmm5
	vpunpcklqdq zmm11, zmm22, zmm23
	vpunpcklqdq zmm12, zmm24, zmm4
	vpunpcklqdq zmm13, zmm25, zmm6
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+1432], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2112], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4152], zmm31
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
	vmovdqu64 ZMMWORD PTR [rdi+3472], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4832], zmm31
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
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+1496], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2176], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4216], zmm31
	vpunpckhqdq zmm10, zmm0, zmm1
	vpunpckhqdq zmm11, zmm16, zmm17
	vpunpckhqdq zmm12, zmm18, zmm19
	vpunpckhqdq zmm13, zmm20, zmm2
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [rdi+816], zmm31
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+2856], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+3536], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4896], zmm31
	vpunpcklqdq zmm10, zmm3, zmm21
	vpunpcklqdq zmm11, zmm5, zmm22
	vpunpcklqdq zmm12, zmm23, zmm24
	vpunpcklqdq zmm13, zmm4, zmm25
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+1560], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2240], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4280], zmm31
	vpunpckhqdq zmm10, zmm3, zmm21
	vpunpckhqdq zmm11, zmm5, zmm22
	vpunpckhqdq zmm12, zmm23, zmm24
	vpunpckhqdq zmm13, zmm4, zmm25
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [rdi+880], zmm31
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+2920], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+3600], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4960], zmm31
	vpunpcklqdq zmm10, zmm21, zmm5
	vpunpcklqdq zmm11, zmm22, zmm23
	vpunpcklqdq zmm12, zmm24, zmm4
	vpunpcklqdq zmm13, zmm25, zmm6
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+1568], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+2248], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm31
	vpunpckhqdq zmm10, zmm21, zmm5
	vpunpckhqdq zmm11, zmm22, zmm23
	vpunpckhqdq zmm12, zmm24, zmm4
	vpunpckhqdq zmm13, zmm25, zmm6
	vshufi64x2 zmm14, zmm10, zmm11, 136
	vshufi64x2 zmm10, zmm10, zmm11, 221
	vshufi64x2 zmm15, zmm12, zmm13, 136
	vshufi64x2 zmm11, zmm12, zmm13, 221
	vshufi64x2 zmm31, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [rdi+888], zmm31
	vshufi64x2 zmm31, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [rdi+2928], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [rdi+3608], zmm31
	vshufi64x2 zmm31, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [rdi+4968], zmm31
	vmovdqu64 ZMMWORD PTR [r8+0], zmm0
	vmovdqu64 ZMMWORD PTR [r8+64], zmm1
	vmovdqu64 ZMMWORD PTR [r8+128], zmm16
	vmovdqu64 ZMMWORD PTR [r8+192], zmm17
	vmovdqu64 ZMMWORD PTR [r8+256], zmm18
	vmovdqu64 ZMMWORD PTR [r8+320], zmm19
	vmovdqu64 ZMMWORD PTR [r8+384], zmm20
	vmovdqu64 ZMMWORD PTR [r8+448], zmm2
	vmovdqu64 ZMMWORD PTR [r8+512], zmm3
	vmovdqu64 ZMMWORD PTR [r8+576], zmm21
	vmovdqu64 ZMMWORD PTR [r8+640], zmm5
	vmovdqu64 ZMMWORD PTR [r8+704], zmm22
	vmovdqu64 ZMMWORD PTR [r8+768], zmm23
	vmovdqu64 ZMMWORD PTR [r8+832], zmm24
	vmovdqu64 ZMMWORD PTR [r8+896], zmm4
	vmovdqu64 ZMMWORD PTR [r8+960], zmm25
	vmovdqu64 ZMMWORD PTR [r8+1024], zmm6
	vmovdqu64 ZMMWORD PTR [r8+1088], zmm7
	vmovdqu64 ZMMWORD PTR [r8+1152], zmm26
	vmovdqu64 ZMMWORD PTR [r8+1216], zmm27
	vmovdqu64 ZMMWORD PTR [r8+1280], zmm28
	vmovdqu64 ZMMWORD PTR [r8+1344], zmm29
	vmovdqu64 ZMMWORD PTR [r8+1408], zmm30
	vmovdqu64 ZMMWORD PTR [r8+1472], zmm8
	vmovdqu64 ZMMWORD PTR [r8+1536], zmm9
	lea r9, [rdi+952]
	lea r10, [rdi+2312]
	lea r11, [rdi+3672]
	call 5f
	vmovdqu64 YMMWORD PTR [r8+1600], ymm0
	vmovdqu64 YMMWORD PTR [r8+1632], ymm1
	vmovdqu64 YMMWORD PTR [r8+1664], ymm16
	vmovdqu64 YMMWORD PTR [r8+1696], ymm17
	vmovdqu64 YMMWORD PTR [r8+1728], ymm18
	vmovdqu64 YMMWORD PTR [r8+1760], ymm19
	vmovdqu64 YMMWORD PTR [r8+1792], ymm20
	vmovdqu64 YMMWORD PTR [r8+1824], ymm2
	vmovdqu64 YMMWORD PTR [r8+1856], ymm3
	vmovdqu64 YMMWORD PTR [r8+1888], ymm21
	vmovdqu64 YMMWORD PTR [r8+1920], ymm5
	vmovdqu64 YMMWORD PTR [r8+1952], ymm22
	vmovdqu64 YMMWORD PTR [r8+1984], ymm23
	vmovdqu64 YMMWORD PTR [r8+2016], ymm24
	vmovdqu64 YMMWORD PTR [r8+2048], ymm4
	vmovdqu64 YMMWORD PTR [r8+2080], ymm25
	vmovdqu64 YMMWORD PTR [r8+2112], ymm6
	vmovdqu64 YMMWORD PTR [r8+2144], ymm7
	vmovdqu64 YMMWORD PTR [r8+2176], ymm26
	vmovdqu64 YMMWORD PTR [r8+2208], ymm27
	vmovdqu64 YMMWORD PTR [r8+2240], ymm28
	vmovdqu64 YMMWORD PTR [r8+2272], ymm29
	vmovdqu64 YMMWORD PTR [r8+2304], ymm30
	vmovdqu64 YMMWORD PTR [r8+2336], ymm8
	vmovdqu64 YMMWORD PTR [r8+2368], ymm9
	mov eax, 8
	kmovw k1, eax
	vpbroadcastq zmm0{{k1}}, QWORD PTR [r8+48]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [r8+112]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [r8+176]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [r8+240]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [r8+304]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [r8+368]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [r8+432]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [r8+496]
	vpbroadcastq zmm3{{k1}}, QWORD PTR [r8+560]
	vpbroadcastq zmm21{{k1}}, QWORD PTR [r8+624]
	vpbroadcastq zmm5{{k1}}, QWORD PTR [r8+688]
	vpbroadcastq zmm22{{k1}}, QWORD PTR [r8+752]
	vpbroadcastq zmm23{{k1}}, QWORD PTR [r8+816]
	vpbroadcastq zmm24{{k1}}, QWORD PTR [r8+880]
	vpbroadcastq zmm4{{k1}}, QWORD PTR [r8+944]
	vpbroadcastq zmm25{{k1}}, QWORD PTR [r8+1008]
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8+1072]
	vpbroadcastq zmm7{{k1}}, QWORD PTR [r8+1136]
	vpbroadcastq zmm26{{k1}}, QWORD PTR [r8+1200]
	vpbroadcastq zmm27{{k1}}, QWORD PTR [r8+1264]
	vpbroadcastq zmm28{{k1}}, QWORD PTR [r8+1328]
	vpbroadcastq zmm29{{k1}}, QWORD PTR [r8+1392]
	vpbroadcastq zmm30{{k1}}, QWORD PTR [r8+1456]
	vpbroadcastq zmm8{{k1}}, QWORD PTR [r8+1520]
	vpbroadcastq zmm9{{k1}}, QWORD PTR [r8+1584]
	lea r11, [rdi+4352]
	call 5f
	vmovdqu64 YMMWORD PTR [r8+2400], ymm0
	vmovdqu64 YMMWORD PTR [r8+2432], ymm1
	vmovdqu64 YMMWORD PTR [r8+2464], ymm16
	vmovdqu64 YMMWORD PTR [r8+2496], ymm17
	vmovdqu64 YMMWORD PTR [r8+2528], ymm18
	vmovdqu64 YMMWORD PTR [r8+2560], ymm19
	vmovdqu64 YMMWORD PTR [r8+2592], ymm20
	vmovdqu64 YMMWORD PTR [r8+2624], ymm2
	vmovdqu64 YMMWORD PTR [r8+2656], ymm3
	vmovdqu64 YMMWORD PTR [r8+2688], ymm21
	vmovdqu64 YMMWORD PTR [r8+2720], ymm5
	vmovdqu64 YMMWORD PTR [r8+2752], ymm22
	vmovdqu64 YMMWORD PTR [r8+2784], ymm23
	vmovdqu64 YMMWORD PTR [r8+2816], ymm24
	vmovdqu64 YMMWORD PTR [r8+2848], ymm4
	vmovdqu64 YMMWORD PTR [r8+2880], ymm25
	vmovdqu64 YMMWORD PTR [r8+2912], ymm6
	vmovdqu64 YMMWORD PTR [r8+2944], ymm7
	vmovdqu64 YMMWORD PTR [r8+2976], ymm26
	vmovdqu64 YMMWORD PTR [r8+3008], ymm27
	vmovdqu64 YMMWORD PTR [r8+3040], ymm28
	vmovdqu64 YMMWORD PTR [r8+3072], ymm29
	vmovdqu64 YMMWORD PTR [r8+3104], ymm30
	vmovdqu64 YMMWORD PTR [r8+3136], ymm8
	vmovdqu64 YMMWORD PTR [r8+3168], ymm9
	mov eax, 4
	kmovw k1, eax
	vpbroadcastq zmm0{{k1}}, QWORD PTR [r8+40]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [r8+104]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [r8+168]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [r8+232]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [r8+296]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [r8+360]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [r8+424]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [r8+488]
	vpbroadcastq zmm3{{k1}}, QWORD PTR [r8+552]
	vpbroadcastq zmm21{{k1}}, QWORD PTR [r8+616]
	vpbroadcastq zmm5{{k1}}, QWORD PTR [r8+680]
	vpbroadcastq zmm22{{k1}}, QWORD PTR [r8+744]
	vpbroadcastq zmm23{{k1}}, QWORD PTR [r8+808]
	vpbroadcastq zmm24{{k1}}, QWORD PTR [r8+872]
	vpbroadcastq zmm4{{k1}}, QWORD PTR [r8+936]
	vpbroadcastq zmm25{{k1}}, QWORD PTR [r8+1000]
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8+1064]
	vpbroadcastq zmm7{{k1}}, QWORD PTR [r8+1128]
	vpbroadcastq zmm26{{k1}}, QWORD PTR [r8+1192]
	vpbroadcastq zmm27{{k1}}, QWORD PTR [r8+1256]
	vpbroadcastq zmm28{{k1}}, QWORD PTR [r8+1320]
	vpbroadcastq zmm29{{k1}}, QWORD PTR [r8+1384]
	vpbroadcastq zmm30{{k1}}, QWORD PTR [r8+1448]
	vpbroadcastq zmm8{{k1}}, QWORD PTR [r8+1512]
	vpbroadcastq zmm9{{k1}}, QWORD PTR [r8+1576]
	lea r10, [rdi+2992]
	call 5f
	mov eax, 2
	kmovw k1, eax
	vpbroadcastq zmm0{{k1}}, QWORD PTR [r8+32]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [r8+96]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [r8+160]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [r8+224]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [r8+288]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [r8+352]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [r8+416]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [r8+480]
	vpbroadcastq zmm3{{k1}}, QWORD PTR [r8+544]
	vpbroadcastq zmm21{{k1}}, QWORD PTR [r8+608]
	vpbroadcastq zmm5{{k1}}, QWORD PTR [r8+672]
	vpbroadcastq zmm22{{k1}}, QWORD PTR [r8+736]
	vpbroadcastq zmm23{{k1}}, QWORD PTR [r8+800]
	vpbroadcastq zmm24{{k1}}, QWORD PTR [r8+864]
	vpbroadcastq zmm4{{k1}}, QWORD PTR [r8+928]
	vpbroadcastq zmm25{{k1}}, QWORD PTR [r8+992]
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8+1056]
	vpbroadcastq zmm7{{k1}}, QWORD PTR [r8+1120]
	vpbroadcastq zmm26{{k1}}, QWORD PTR [r8+1184]
	vpbroadcastq zmm27{{k1}}, QWORD PTR [r8+1248]
	vpbroadcastq zmm28{{k1}}, QWORD PTR [r8+1312]
	vpbroadcastq zmm29{{k1}}, QWORD PTR [r8+1376]
	vpbroadcastq zmm30{{k1}}, QWORD PTR [r8+1440]
	vpbroadcastq zmm8{{k1}}, QWORD PTR [r8+1504]
	vpbroadcastq zmm9{{k1}}, QWORD PTR [r8+1568]
	lea r9, [rdi+1632]
	call 5f
	mov eax, 8
	kmovw k1, eax
	vpbroadcastq zmm0{{k1}}, QWORD PTR [r8+56]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [r8+120]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [r8+184]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [r8+248]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [r8+312]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [r8+376]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [r8+440]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [r8+504]
	vpbroadcastq zmm3{{k1}}, QWORD PTR [r8+568]
	vpbroadcastq zmm21{{k1}}, QWORD PTR [r8+632]
	vpbroadcastq zmm5{{k1}}, QWORD PTR [r8+696]
	vpbroadcastq zmm22{{k1}}, QWORD PTR [r8+760]
	vpbroadcastq zmm23{{k1}}, QWORD PTR [r8+824]
	vpbroadcastq zmm24{{k1}}, QWORD PTR [r8+888]
	vpbroadcastq zmm4{{k1}}, QWORD PTR [r8+952]
	vpbroadcastq zmm25{{k1}}, QWORD PTR [r8+1016]
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8+1080]
	vpbroadcastq zmm7{{k1}}, QWORD PTR [r8+1144]
	vpbroadcastq zmm26{{k1}}, QWORD PTR [r8+1208]
	vpbroadcastq zmm27{{k1}}, QWORD PTR [r8+1272]
	vpbroadcastq zmm28{{k1}}, QWORD PTR [r8+1336]
	vpbroadcastq zmm29{{k1}}, QWORD PTR [r8+1400]
	vpbroadcastq zmm30{{k1}}, QWORD PTR [r8+1464]
	vpbroadcastq zmm8{{k1}}, QWORD PTR [r8+1528]
	vpbroadcastq zmm9{{k1}}, QWORD PTR [r8+1592]
	lea r11, [rdi+5032]
	call 5f
	mov eax, 4
	kmovw k1, eax
	vpbroadcastq zmm0{{k1}}, QWORD PTR [r8+1624]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [r8+1656]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [r8+1688]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [r8+1720]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [r8+1752]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [r8+1784]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [r8+1816]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [r8+1848]
	vpbroadcastq zmm3{{k1}}, QWORD PTR [r8+1880]
	vpbroadcastq zmm21{{k1}}, QWORD PTR [r8+1912]
	vpbroadcastq zmm5{{k1}}, QWORD PTR [r8+1944]
	vpbroadcastq zmm22{{k1}}, QWORD PTR [r8+1976]
	vpbroadcastq zmm23{{k1}}, QWORD PTR [r8+2008]
	vpbroadcastq zmm24{{k1}}, QWORD PTR [r8+2040]
	vpbroadcastq zmm4{{k1}}, QWORD PTR [r8+2072]
	vpbroadcastq zmm25{{k1}}, QWORD PTR [r8+2104]
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8+2136]
	vpbroadcastq zmm7{{k1}}, QWORD PTR [r8+2168]
	vpbroadcastq zmm26{{k1}}, QWORD PTR [r8+2200]
	vpbroadcastq zmm27{{k1}}, QWORD PTR [r8+2232]
	vpbroadcastq zmm28{{k1}}, QWORD PTR [r8+2264]
	vpbroadcastq zmm29{{k1}}, QWORD PTR [r8+2296]
	vpbroadcastq zmm30{{k1}}, QWORD PTR [r8+2328]
	vpbroadcastq zmm8{{k1}}, QWORD PTR [r8+2360]
	vpbroadcastq zmm9{{k1}}, QWORD PTR [r8+2392]
	lea r10, [rdi+3808]
	call 5f
	mov eax, 2
	kmovw k1, eax
	vpbroadcastq zmm0{{k1}}, QWORD PTR [r8+2416]
	vpbroadcastq zmm1{{k1}}, QWORD PTR [r8+2448]
	vpbroadcastq zmm16{{k1}}, QWORD PTR [r8+2480]
	vpbroadcastq zmm17{{k1}}, QWORD PTR [r8+2512]
	vpbroadcastq zmm18{{k1}}, QWORD PTR [r8+2544]
	vpbroadcastq zmm19{{k1}}, QWORD PTR [r8+2576]
	vpbroadcastq zmm20{{k1}}, QWORD PTR [r8+2608]
	vpbroadcastq zmm2{{k1}}, QWORD PTR [r8+2640]
	vpbroadcastq zmm3{{k1}}, QWORD PTR [r8+2672]
	vpbroadcastq zmm21{{k1}}, QWORD PTR [r8+2704]
	vpbroadcastq zmm5{{k1}}, QWORD PTR [r8+2736]
	vpbroadcastq zmm22{{k1}}, QWORD PTR [r8+2768]
	vpbroadcastq zmm23{{k1}}, QWORD PTR [r8+2800]
	vpbroadcastq zmm24{{k1}}, QWORD PTR [r8+2832]
	vpbroadcastq zmm4{{k1}}, QWORD PTR [r8+2864]
	vpbroadcastq zmm25{{k1}}, QWORD PTR [r8+2896]
	vpbroadcastq zmm6{{k1}}, QWORD PTR [r8+2928]
	vpbroadcastq zmm7{{k1}}, QWORD PTR [r8+2960]
	vpbroadcastq zmm26{{k1}}, QWORD PTR [r8+2992]
	vpbroadcastq zmm27{{k1}}, QWORD PTR [r8+3024]
	vpbroadcastq zmm28{{k1}}, QWORD PTR [r8+3056]
	vpbroadcastq zmm29{{k1}}, QWORD PTR [r8+3088]
	vpbroadcastq zmm30{{k1}}, QWORD PTR [r8+3120]
	vpbroadcastq zmm8{{k1}}, QWORD PTR [r8+3152]
	vpbroadcastq zmm9{{k1}}, QWORD PTR [r8+3184]
	lea r9, [rdi+2584]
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
        r#".base64 "SYmYQAkAAE2JoEgJAABNiahQCQAATYmwWAkAAEyJw0mJzEmJ9U2Jzg=="
call {vg_mldsa_masks_ahead8_avx512}
.base64 "TYX2"
jne 20f
jmp 21f
20:
.base64 "TInnvogAAAC6AAAAAEyJ6UiBwagCAABBuCACAABJidk="
call {vg_keccak_absorb_scratch_avx512}
21:
.base64 "SInaSIuaQAkAAEyLokgJAABMi6pQCQAATIuyWAkAAMM="
.p2align 6"#,
        vg_mldsa_masks_ahead8_avx512 = sym crate::mldsa65::vg_mldsa_masks_ahead8_avx512::vg_mldsa_masks_ahead8_avx512,
        vg_keccak_absorb_scratch_avx512 = sym crate::mldsa44::vg_keccak_absorb_scratch_avx512::vg_keccak_absorb_scratch_avx512,
    )
}
