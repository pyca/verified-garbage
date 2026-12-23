// The functions of `src/internal/vg_mldsa_masks_ahead8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead8_avx512:
	mov r10, rdi
	mov r11, rsi
	mov r9, rcx
	mov rdi, r8
	mov rsi, r8
	add rsi, 800
	mov rcx, r8
	add rcx, 2368
	mov r8, rdx
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+2336], ymm0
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
	mov r10d, 5
20:
	vmovq xmm1, QWORD PTR [r11]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi]
	vmovdqu YMMWORD PTR [rdi], ymm1
	vmovq xmm1, QWORD PTR [r11+8]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+32]
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vmovq xmm1, QWORD PTR [r11+16]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+64]
	vmovdqu YMMWORD PTR [rdi+64], ymm1
	vmovq xmm1, QWORD PTR [r11+24]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+96]
	vmovdqu YMMWORD PTR [rdi+96], ymm1
	vmovq xmm1, QWORD PTR [r11+32]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+128]
	vmovdqu YMMWORD PTR [rdi+128], ymm1
	vmovq xmm1, QWORD PTR [r11+40]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+160]
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vmovq xmm1, QWORD PTR [r11+48]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+192]
	vmovdqu YMMWORD PTR [rdi+192], ymm1
	vmovq xmm1, QWORD PTR [r11+56]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+224]
	vmovdqu YMMWORD PTR [rdi+224], ymm1
	vmovq xmm1, QWORD PTR [r11+64]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+256]
	vmovdqu YMMWORD PTR [rdi+256], ymm1
	vmovq xmm1, QWORD PTR [r11+72]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+288]
	vmovdqu YMMWORD PTR [rdi+288], ymm1
	vmovq xmm1, QWORD PTR [r11+80]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+320]
	vmovdqu YMMWORD PTR [rdi+320], ymm1
	vmovq xmm1, QWORD PTR [r11+88]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+352]
	vmovdqu YMMWORD PTR [rdi+352], ymm1
	vmovq xmm1, QWORD PTR [r11+96]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+384]
	vmovdqu YMMWORD PTR [rdi+384], ymm1
	vmovq xmm1, QWORD PTR [r11+104]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+416]
	vmovdqu YMMWORD PTR [rdi+416], ymm1
	vmovq xmm1, QWORD PTR [r11+112]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+448]
	vmovdqu YMMWORD PTR [rdi+448], ymm1
	vmovq xmm1, QWORD PTR [r11+120]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+480]
	vmovdqu YMMWORD PTR [rdi+480], ymm1
	vmovq xmm1, QWORD PTR [r11+128]
	vpxor ymm1, ymm1, YMMWORD PTR [rdi+512]
	vmovdqu YMMWORD PTR [rdi+512], ymm1
	mov rdx, rdi
	add rdx, 1600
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
	jne 21b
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
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8], ymm4
	vmovdqu YMMWORD PTR [r8+1360], ymm2
	vmovdqu YMMWORD PTR [r8+680], ymm3
	vmovdqu YMMWORD PTR [r8+2040], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+128]
	vmovdqu ymm1, YMMWORD PTR [rdi+192]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+160]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+160]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+224]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+224]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+32], ymm4
	vmovdqu YMMWORD PTR [r8+1392], ymm2
	vmovdqu YMMWORD PTR [r8+712], ymm3
	vmovdqu YMMWORD PTR [r8+2072], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+256]
	vmovdqu ymm1, YMMWORD PTR [rdi+320]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+288]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+288]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+352]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+352]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+64], ymm4
	vmovdqu YMMWORD PTR [r8+1424], ymm2
	vmovdqu YMMWORD PTR [r8+744], ymm3
	vmovdqu YMMWORD PTR [r8+2104], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+384]
	vmovdqu ymm1, YMMWORD PTR [rdi+448]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+416]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+416]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+480]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+480]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+96], ymm4
	vmovdqu YMMWORD PTR [r8+1456], ymm2
	vmovdqu YMMWORD PTR [r8+776], ymm3
	vmovdqu YMMWORD PTR [r8+2136], ymm0
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+808], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+1488], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+2168], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+800]
	vmovdqu ymm1, YMMWORD PTR [rdi+864]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+832]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+832]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+896]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+896]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+2720], ymm4
	vmovdqu YMMWORD PTR [r8+4080], ymm2
	vmovdqu YMMWORD PTR [r8+3400], ymm3
	vmovdqu YMMWORD PTR [r8+4760], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+928]
	vmovdqu ymm1, YMMWORD PTR [rdi+992]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+960]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+960]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+1024]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+1024]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+2752], ymm4
	vmovdqu YMMWORD PTR [r8+4112], ymm2
	vmovdqu YMMWORD PTR [r8+3432], ymm3
	vmovdqu YMMWORD PTR [r8+4792], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+1056]
	vmovdqu ymm1, YMMWORD PTR [rdi+1120]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+1088]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+1088]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+1152]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+1152]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+2784], ymm4
	vmovdqu YMMWORD PTR [r8+4144], ymm2
	vmovdqu YMMWORD PTR [r8+3464], ymm3
	vmovdqu YMMWORD PTR [r8+4824], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+1184]
	vmovdqu ymm1, YMMWORD PTR [rdi+1248]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+1216]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+1216]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+1280]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+1280]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+2816], ymm4
	vmovdqu YMMWORD PTR [r8+4176], ymm2
	vmovdqu YMMWORD PTR [r8+3496], ymm3
	vmovdqu YMMWORD PTR [r8+4856], ymm0
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [r8+2848], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [r8+3528], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [r8+4208], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [r8+4888], rax
	add r8, 136
	add r11, 136
	sub r10, 1
	jne 20b
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r9], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r9+8], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r9+16], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r9+24], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [r9+32], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [r9+40], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [r9+48], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [r9+56], rax
	mov rax, QWORD PTR [rdi+256]
	mov QWORD PTR [r9+64], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [r9+72], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [r9+80], rax
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [r9+88], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [r9+96], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [r9+104], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [r9+112], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [r9+120], rax
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r9+128], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [r9+136], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [r9+144], rax
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [r9+152], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [r9+160], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [r9+168], rax
	mov rax, QWORD PTR [rdi+704]
	mov QWORD PTR [r9+176], rax
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [r9+184], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [r9+192], rax
	vzeroupper
	ret
	.p2align 6
