// The functions of `src/internal/vg_mldsa_masks_ahead5_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead5_avx512:
	test r9, r9
	jne 20f
	mov r9d, 5
	call {vg_mldsa_masks_ahead8_avx512}
	jmp 21f
20:
	mov QWORD PTR [r8+2368], rbx
	mov QWORD PTR [r8+2376], r12
	mov QWORD PTR [r8+2384], r13
	mov QWORD PTR [r8+2392], r14
	mov rbx, r8
	mov r12, rcx
	mov r13, rsi
	mov r14, rdx
	mov r9d, 3
	call {vg_mldsa_masks_ahead8_avx512}
	mov rdi, rbx
	mov r11, r13
	add r11, 408
	mov r8, r14
	add r8, 408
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
	add rdi, 792
	mov r10d, 4
22:
	vmovq xmm10, QWORD PTR [r11]
	vpxorq zmm0, zmm0, zmm10
	vmovq xmm10, QWORD PTR [r11+8]
	vpxorq zmm1, zmm1, zmm10
	vmovq xmm10, QWORD PTR [r11+16]
	vpxorq zmm16, zmm16, zmm10
	vmovq xmm10, QWORD PTR [r11+24]
	vpxorq zmm17, zmm17, zmm10
	vmovq xmm10, QWORD PTR [r11+32]
	vpxorq zmm18, zmm18, zmm10
	vmovq xmm10, QWORD PTR [r11+40]
	vpxorq zmm19, zmm19, zmm10
	vmovq xmm10, QWORD PTR [r11+48]
	vpxorq zmm20, zmm20, zmm10
	vmovq xmm10, QWORD PTR [r11+56]
	vpxorq zmm2, zmm2, zmm10
	vmovq xmm10, QWORD PTR [r11+64]
	vpxorq zmm3, zmm3, zmm10
	vmovq xmm10, QWORD PTR [r11+72]
	vpxorq zmm21, zmm21, zmm10
	vmovq xmm10, QWORD PTR [r11+80]
	vpxorq zmm5, zmm5, zmm10
	vmovq xmm10, QWORD PTR [r11+88]
	vpxorq zmm22, zmm22, zmm10
	vmovq xmm10, QWORD PTR [r11+96]
	vpxorq zmm23, zmm23, zmm10
	vmovq xmm10, QWORD PTR [r11+104]
	vpxorq zmm24, zmm24, zmm10
	vmovq xmm10, QWORD PTR [r11+112]
	vpxorq zmm4, zmm4, zmm10
	vmovq xmm10, QWORD PTR [r11+120]
	vpxorq zmm25, zmm25, zmm10
	vmovq xmm10, QWORD PTR [r11+128]
	vpxorq zmm6, zmm6, zmm10
	lea rdx, {VG_KECCAK_RC_X8}
	mov rax, -1536
23:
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
	jne 23b
	vmovdqa64 zmm15, zmm16
	vshufi32x4 zmm10, zmm0, zmm15, 68
	vmovdqa64 zmm15, zmm17
	vshufi32x4 zmm11, zmm1, zmm15, 68
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm15, zmm20
	vshufi32x4 zmm12, zmm14, zmm15, 68
	vmovdqa64 zmm14, zmm19
	vshufi32x4 zmm13, zmm14, zmm2, 68
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm11, zmm12, zmm13
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+1360], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+680], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+2040], zmm12
	vshufi32x4 zmm10, zmm3, zmm5, 68
	vmovdqa64 zmm14, zmm21
	vmovdqa64 zmm15, zmm22
	vshufi32x4 zmm11, zmm14, zmm15, 68
	vmovdqa64 zmm14, zmm23
	vshufi32x4 zmm12, zmm14, zmm4, 68
	vmovdqa64 zmm14, zmm24
	vmovdqa64 zmm15, zmm25
	vshufi32x4 zmm13, zmm14, zmm15, 68
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm11, zmm12, zmm13
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+1424], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+744], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+2104], zmm12
	vmovdqa64 zmm14, zmm21
	vmovdqa64 zmm15, zmm22
	vshufi32x4 zmm10, zmm14, zmm15, 68
	vmovdqa64 zmm15, zmm23
	vshufi32x4 zmm11, zmm5, zmm15, 68
	vmovdqa64 zmm14, zmm24
	vmovdqa64 zmm15, zmm25
	vshufi32x4 zmm12, zmm14, zmm15, 68
	vshufi32x4 zmm13, zmm4, zmm6, 68
	vpunpcklqdq zmm14, zmm10, zmm11
	vpunpckhqdq zmm10, zmm10, zmm11
	vpunpcklqdq zmm15, zmm12, zmm13
	vpunpckhqdq zmm11, zmm12, zmm13
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+1432], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+752], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+2112], zmm12
	add r8, 136
	add r11, 136
	sub r10, 1
	cmp r10, 2
	je 24f
	jmp 25f
24:
	add r8, 1768
	mov eax, 1
	kmovw k1, eax
	vmovdqu64 ymm10, YMMWORD PTR [rdi]
	vpblendmq zmm0 {k1}, zmm10, zmm0
	vmovdqu64 ymm10, YMMWORD PTR [rdi+32]
	vpblendmq zmm1 {k1}, zmm10, zmm1
	vmovdqu64 ymm10, YMMWORD PTR [rdi+64]
	vpblendmq zmm16 {k1}, zmm10, zmm16
	vmovdqu64 ymm10, YMMWORD PTR [rdi+96]
	vpblendmq zmm17 {k1}, zmm10, zmm17
	vmovdqu64 ymm10, YMMWORD PTR [rdi+128]
	vpblendmq zmm18 {k1}, zmm10, zmm18
	vmovdqu64 ymm10, YMMWORD PTR [rdi+160]
	vpblendmq zmm19 {k1}, zmm10, zmm19
	vmovdqu64 ymm10, YMMWORD PTR [rdi+192]
	vpblendmq zmm20 {k1}, zmm10, zmm20
	vmovdqu64 ymm10, YMMWORD PTR [rdi+224]
	vpblendmq zmm2 {k1}, zmm10, zmm2
	vmovdqu64 ymm10, YMMWORD PTR [rdi+256]
	vpblendmq zmm3 {k1}, zmm10, zmm3
	vmovdqu64 ymm10, YMMWORD PTR [rdi+288]
	vpblendmq zmm21 {k1}, zmm10, zmm21
	vmovdqu64 ymm10, YMMWORD PTR [rdi+320]
	vpblendmq zmm5 {k1}, zmm10, zmm5
	vmovdqu64 ymm10, YMMWORD PTR [rdi+352]
	vpblendmq zmm22 {k1}, zmm10, zmm22
	vmovdqu64 ymm10, YMMWORD PTR [rdi+384]
	vpblendmq zmm23 {k1}, zmm10, zmm23
	vmovdqu64 ymm10, YMMWORD PTR [rdi+416]
	vpblendmq zmm24 {k1}, zmm10, zmm24
	vmovdqu64 ymm10, YMMWORD PTR [rdi+448]
	vpblendmq zmm4 {k1}, zmm10, zmm4
	vmovdqu64 ymm10, YMMWORD PTR [rdi+480]
	vpblendmq zmm25 {k1}, zmm10, zmm25
	vmovdqu64 ymm10, YMMWORD PTR [rdi+512]
	vpblendmq zmm6 {k1}, zmm10, zmm6
	vmovdqu64 ymm10, YMMWORD PTR [rdi+544]
	vpblendmq zmm7 {k1}, zmm10, zmm7
	vmovdqu64 ymm10, YMMWORD PTR [rdi+576]
	vpblendmq zmm26 {k1}, zmm10, zmm26
	vmovdqu64 ymm10, YMMWORD PTR [rdi+608]
	vpblendmq zmm27 {k1}, zmm10, zmm27
	vmovdqu64 ymm10, YMMWORD PTR [rdi+640]
	vpblendmq zmm28 {k1}, zmm10, zmm28
	vmovdqu64 ymm10, YMMWORD PTR [rdi+672]
	vpblendmq zmm29 {k1}, zmm10, zmm29
	vmovdqu64 ymm10, YMMWORD PTR [rdi+704]
	vpblendmq zmm30 {k1}, zmm10, zmm30
	vmovdqu64 ymm10, YMMWORD PTR [rdi+736]
	vpblendmq zmm8 {k1}, zmm10, zmm8
	vmovdqu64 ymm10, YMMWORD PTR [rdi+768]
	vpblendmq zmm9 {k1}, zmm10, zmm9
25:
	test r10, r10
	jne 22b
	vmovdqa64 zmm10, zmm0
	vmovq QWORD PTR [r12], xmm10
	vmovdqa64 zmm10, zmm1
	vmovq QWORD PTR [r12+8], xmm10
	vmovdqa64 zmm10, zmm16
	vmovq QWORD PTR [r12+16], xmm10
	vmovdqa64 zmm10, zmm17
	vmovq QWORD PTR [r12+24], xmm10
	vmovdqa64 zmm10, zmm18
	vmovq QWORD PTR [r12+32], xmm10
	vmovdqa64 zmm10, zmm19
	vmovq QWORD PTR [r12+40], xmm10
	vmovdqa64 zmm10, zmm20
	vmovq QWORD PTR [r12+48], xmm10
	vmovdqa64 zmm10, zmm2
	vmovq QWORD PTR [r12+56], xmm10
	vmovdqa64 zmm10, zmm3
	vmovq QWORD PTR [r12+64], xmm10
	vmovdqa64 zmm10, zmm21
	vmovq QWORD PTR [r12+72], xmm10
	vmovdqa64 zmm10, zmm5
	vmovq QWORD PTR [r12+80], xmm10
	vmovdqa64 zmm10, zmm22
	vmovq QWORD PTR [r12+88], xmm10
	vmovdqa64 zmm10, zmm23
	vmovq QWORD PTR [r12+96], xmm10
	vmovdqa64 zmm10, zmm24
	vmovq QWORD PTR [r12+104], xmm10
	vmovdqa64 zmm10, zmm4
	vmovq QWORD PTR [r12+112], xmm10
	vmovdqa64 zmm10, zmm25
	vmovq QWORD PTR [r12+120], xmm10
	vmovdqa64 zmm10, zmm6
	vmovq QWORD PTR [r12+128], xmm10
	vmovdqa64 zmm10, zmm7
	vmovq QWORD PTR [r12+136], xmm10
	vmovdqa64 zmm10, zmm26
	vmovq QWORD PTR [r12+144], xmm10
	vmovdqa64 zmm10, zmm27
	vmovq QWORD PTR [r12+152], xmm10
	vmovdqa64 zmm10, zmm28
	vmovq QWORD PTR [r12+160], xmm10
	vmovdqa64 zmm10, zmm29
	vmovq QWORD PTR [r12+168], xmm10
	vmovdqa64 zmm10, zmm30
	vmovq QWORD PTR [r12+176], xmm10
	vmovdqa64 zmm10, zmm8
	vmovq QWORD PTR [r12+184], xmm10
	vmovdqa64 zmm10, zmm9
	vmovq QWORD PTR [r12+192], xmm10
	vzeroupper
	mov rdx, rbx
	mov rbx, QWORD PTR [rdx+2368]
	mov r12, QWORD PTR [rdx+2376]
	mov r13, QWORD PTR [rdx+2384]
	mov r14, QWORD PTR [rdx+2392]
21:
	ret
	.p2align 6
