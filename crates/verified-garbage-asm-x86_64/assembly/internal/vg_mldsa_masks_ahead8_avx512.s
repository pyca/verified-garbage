// The functions of `src/internal/vg_mldsa_masks_ahead8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead8_avx512:
	mov r10, rdi
	mov r11, rsi
	mov rdi, r8
	mov rsi, r8
	add rsi, 800
	mov r8, rdx
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	vmovdqu YMMWORD PTR [rdi+64], ymm0
	vmovdqu YMMWORD PTR [rdi+96], ymm0
	vmovdqu YMMWORD PTR [rdi+128], ymm0
	vmovdqu YMMWORD PTR [rdi+160], ymm0
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	vmovdqu YMMWORD PTR [rdi+224], ymm0
	vmovdqu YMMWORD PTR [rdi+256], ymm0
	vmovdqu YMMWORD PTR [rdi+288], ymm0
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vmovdqu YMMWORD PTR [rdi+352], ymm0
	vmovdqu YMMWORD PTR [rdi+384], ymm0
	vmovdqu YMMWORD PTR [rdi+416], ymm0
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vmovdqu YMMWORD PTR [rdi+480], ymm0
	vmovdqu YMMWORD PTR [rdi+512], ymm0
	vmovdqu YMMWORD PTR [rdi+544], ymm0
	vmovdqu YMMWORD PTR [rdi+576], ymm0
	vmovdqu YMMWORD PTR [rdi+608], ymm0
	vmovdqu YMMWORD PTR [rdi+640], ymm0
	vmovdqu YMMWORD PTR [rdi+672], ymm0
	vmovdqu YMMWORD PTR [rdi+704], ymm0
	vmovdqu YMMWORD PTR [rdi+736], ymm0
	vmovdqu YMMWORD PTR [rdi+768], ymm0
	vmovdqu YMMWORD PTR [rdi+800], ymm0
	vmovdqu YMMWORD PTR [rdi+832], ymm0
	vmovdqu YMMWORD PTR [rdi+864], ymm0
	vmovdqu YMMWORD PTR [rdi+896], ymm0
	vmovdqu YMMWORD PTR [rdi+928], ymm0
	vmovdqu YMMWORD PTR [rdi+960], ymm0
	vmovdqu YMMWORD PTR [rdi+992], ymm0
	vmovdqu YMMWORD PTR [rdi+1024], ymm0
	vmovdqu YMMWORD PTR [rdi+1056], ymm0
	vmovdqu YMMWORD PTR [rdi+1088], ymm0
	vmovdqu YMMWORD PTR [rdi+1120], ymm0
	vmovdqu YMMWORD PTR [rdi+1152], ymm0
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm0
	vmovdqu YMMWORD PTR [rdi+1248], ymm0
	vmovdqu YMMWORD PTR [rdi+1280], ymm0
	vmovdqu YMMWORD PTR [rdi+1312], ymm0
	vmovdqu YMMWORD PTR [rdi+1344], ymm0
	vmovdqu YMMWORD PTR [rdi+1376], ymm0
	vmovdqu YMMWORD PTR [rdi+1408], ymm0
	vmovdqu YMMWORD PTR [rdi+1440], ymm0
	vmovdqu YMMWORD PTR [rdi+1472], ymm0
	vmovdqu YMMWORD PTR [rdi+1504], ymm0
	vmovdqu YMMWORD PTR [rdi+1536], ymm0
	vmovdqu YMMWORD PTR [rdi+1568], ymm0
	mov edx, 0
	mov rax, QWORD PTR [r10]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi], ymm1
	vmovdqu YMMWORD PTR [rdi+800], ymm1
	mov QWORD PTR [rdi], rdx
	mov rax, QWORD PTR [r10+8]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vmovdqu YMMWORD PTR [rdi+832], ymm1
	mov QWORD PTR [rdi+32], rdx
	mov rax, QWORD PTR [r10+16]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+64], ymm1
	vmovdqu YMMWORD PTR [rdi+864], ymm1
	mov QWORD PTR [rdi+64], rdx
	mov rax, QWORD PTR [r10+24]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+96], ymm1
	vmovdqu YMMWORD PTR [rdi+896], ymm1
	mov QWORD PTR [rdi+96], rdx
	mov rax, QWORD PTR [r10+32]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+128], ymm1
	vmovdqu YMMWORD PTR [rdi+928], ymm1
	mov QWORD PTR [rdi+128], rdx
	mov rax, QWORD PTR [r10+40]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vmovdqu YMMWORD PTR [rdi+960], ymm1
	mov QWORD PTR [rdi+160], rdx
	mov rax, QWORD PTR [r10+48]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+192], ymm1
	vmovdqu YMMWORD PTR [rdi+992], ymm1
	mov QWORD PTR [rdi+192], rdx
	mov rax, QWORD PTR [r10+56]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+224], ymm1
	vmovdqu YMMWORD PTR [rdi+1024], ymm1
	mov QWORD PTR [rdi+224], rdx
	movabs rax, -9223372036854775808
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+512], ymm1
	vmovdqu YMMWORD PTR [rdi+1312], ymm1
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [r10+64]
	add rax, 2031616
	mov QWORD PTR [rdi+264], rax
	add rax, 1
	mov QWORD PTR [rdi+272], rax
	add rax, 1
	mov QWORD PTR [rdi+280], rax
	add rax, 1
	mov QWORD PTR [rdi+1056], rax
	add rax, 1
	mov QWORD PTR [rdi+1064], rax
	add rax, 1
	mov QWORD PTR [rdi+1072], rax
	add rax, 1
	mov QWORD PTR [rdi+1080], rax
	add rax, 1
	mov r10, r9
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
	mov eax, dword ptr {VG_CPU_FEATURES}
	test rax, 285212672
	lea rdx, {VG_KECCAK_RC_X8}
	mov rax, -1536
	jne 21f
23:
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
	jne 23b
	jmp 22f
21:
24:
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
	vmovdqu32 zmm15, ZMMWORD PTR [rdx+rax*1+1536]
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
	vmovdqu32 zmm15, ZMMWORD PTR [rdx+rax*1+1600]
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
	add rax, 128
	jne 24b
22:
	vpunpcklqdq zmm10, zmm0, zmm1
	vmovdqa64 zmm14, zmm16
	vmovdqa64 zmm15, zmm17
	vpunpcklqdq zmm11, zmm14, zmm15
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm15, zmm19
	vpunpcklqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm14, zmm20
	vpunpcklqdq zmm13, zmm14, zmm2
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+2720], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+1360], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+4080], zmm12
	vpunpckhqdq zmm10, zmm0, zmm1
	vmovdqa64 zmm14, zmm16
	vmovdqa64 zmm15, zmm17
	vpunpckhqdq zmm11, zmm14, zmm15
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm15, zmm19
	vpunpckhqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm14, zmm20
	vpunpckhqdq zmm13, zmm14, zmm2
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+680], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+3400], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+2040], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+4760], zmm12
	vmovdqa64 zmm15, zmm21
	vpunpcklqdq zmm10, zmm3, zmm15
	vmovdqa64 zmm15, zmm22
	vpunpcklqdq zmm11, zmm5, zmm15
	vmovdqa64 zmm14, zmm23
	vmovdqa64 zmm15, zmm24
	vpunpcklqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm15, zmm25
	vpunpcklqdq zmm13, zmm4, zmm15
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+64], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+2784], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+1424], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+4144], zmm12
	vmovdqa64 zmm15, zmm21
	vpunpckhqdq zmm10, zmm3, zmm15
	vmovdqa64 zmm15, zmm22
	vpunpckhqdq zmm11, zmm5, zmm15
	vmovdqa64 zmm14, zmm23
	vmovdqa64 zmm15, zmm24
	vpunpckhqdq zmm12, zmm14, zmm15
	vmovdqa64 zmm15, zmm25
	vpunpckhqdq zmm13, zmm4, zmm15
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+744], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+3464], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+2104], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+4824], zmm12
	vmovdqa64 zmm14, zmm21
	vpunpcklqdq zmm10, zmm14, zmm5
	vmovdqa64 zmm14, zmm22
	vmovdqa64 zmm15, zmm23
	vpunpcklqdq zmm11, zmm14, zmm15
	vmovdqa64 zmm14, zmm24
	vpunpcklqdq zmm12, zmm14, zmm4
	vmovdqa64 zmm14, zmm25
	vpunpcklqdq zmm13, zmm14, zmm6
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+72], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+2792], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+1432], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+4152], zmm12
	vmovdqa64 zmm14, zmm21
	vpunpckhqdq zmm10, zmm14, zmm5
	vmovdqa64 zmm14, zmm22
	vmovdqa64 zmm15, zmm23
	vpunpckhqdq zmm11, zmm14, zmm15
	vmovdqa64 zmm14, zmm24
	vpunpckhqdq zmm12, zmm14, zmm4
	vmovdqa64 zmm14, zmm25
	vpunpckhqdq zmm13, zmm14, zmm6
	vshufi32x4 zmm14, zmm10, zmm11, 136
	vshufi32x4 zmm10, zmm10, zmm11, 221
	vshufi32x4 zmm15, zmm12, zmm13, 136
	vshufi32x4 zmm11, zmm12, zmm13, 221
	vshufi32x4 zmm12, zmm14, zmm15, 136
	vmovdqu64 ZMMWORD PTR [r8+752], zmm12
	vshufi32x4 zmm12, zmm14, zmm15, 221
	vmovdqu64 ZMMWORD PTR [r8+3472], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 136
	vmovdqu64 ZMMWORD PTR [r8+2112], zmm12
	vshufi32x4 zmm12, zmm10, zmm11, 221
	vmovdqu64 ZMMWORD PTR [r8+4832], zmm12
	add r8, 136
	add r11, 136
	sub r10, 1
	jne 20b
	vmovdqa64 zmm10, zmm0
	vmovq QWORD PTR [rcx], xmm10
	vmovdqa64 zmm10, zmm1
	vmovq QWORD PTR [rcx+8], xmm10
	vmovdqa64 zmm10, zmm16
	vmovq QWORD PTR [rcx+16], xmm10
	vmovdqa64 zmm10, zmm17
	vmovq QWORD PTR [rcx+24], xmm10
	vmovdqa64 zmm10, zmm18
	vmovq QWORD PTR [rcx+32], xmm10
	vmovdqa64 zmm10, zmm19
	vmovq QWORD PTR [rcx+40], xmm10
	vmovdqa64 zmm10, zmm20
	vmovq QWORD PTR [rcx+48], xmm10
	vmovdqa64 zmm10, zmm2
	vmovq QWORD PTR [rcx+56], xmm10
	vmovdqa64 zmm10, zmm3
	vmovq QWORD PTR [rcx+64], xmm10
	vmovdqa64 zmm10, zmm21
	vmovq QWORD PTR [rcx+72], xmm10
	vmovdqa64 zmm10, zmm5
	vmovq QWORD PTR [rcx+80], xmm10
	vmovdqa64 zmm10, zmm22
	vmovq QWORD PTR [rcx+88], xmm10
	vmovdqa64 zmm10, zmm23
	vmovq QWORD PTR [rcx+96], xmm10
	vmovdqa64 zmm10, zmm24
	vmovq QWORD PTR [rcx+104], xmm10
	vmovdqa64 zmm10, zmm4
	vmovq QWORD PTR [rcx+112], xmm10
	vmovdqa64 zmm10, zmm25
	vmovq QWORD PTR [rcx+120], xmm10
	vmovdqa64 zmm10, zmm6
	vmovq QWORD PTR [rcx+128], xmm10
	vmovdqa64 zmm10, zmm7
	vmovq QWORD PTR [rcx+136], xmm10
	vmovdqa64 zmm10, zmm26
	vmovq QWORD PTR [rcx+144], xmm10
	vmovdqa64 zmm10, zmm27
	vmovq QWORD PTR [rcx+152], xmm10
	vmovdqa64 zmm10, zmm28
	vmovq QWORD PTR [rcx+160], xmm10
	vmovdqa64 zmm10, zmm29
	vmovq QWORD PTR [rcx+168], xmm10
	vmovdqa64 zmm10, zmm30
	vmovq QWORD PTR [rcx+176], xmm10
	vmovdqa64 zmm10, zmm8
	vmovq QWORD PTR [rcx+184], xmm10
	vmovdqa64 zmm10, zmm9
	vmovq QWORD PTR [rcx+192], xmm10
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
	vzeroupper
	ret
	.p2align 6
