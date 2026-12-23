// The functions of `src/internal/vg_shake256_66x4_avx512_zen5.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake256_66x4_avx512_zen5:
	mov r11, rdi
	mov r8, rsi
	mov rdi, rdx
	mov rsi, rdx
	add rsi, 800
	mov rcx, rdx
	add rcx, 2368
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
	movabs rdx, -9223372036854775808
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rdi+32], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [r11+32]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [r11+40]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [r11+48]
	mov QWORD PTR [rdi+192], rax
	mov rax, QWORD PTR [r11+56]
	mov QWORD PTR [rdi+224], rax
	movzx eax, WORD PTR [r11+64]
	or eax, 2031616
	mov QWORD PTR [rdi+256], rax
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [r11+66]
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [r11+74]
	mov QWORD PTR [rdi+40], rax
	mov rax, QWORD PTR [r11+82]
	mov QWORD PTR [rdi+72], rax
	mov rax, QWORD PTR [r11+90]
	mov QWORD PTR [rdi+104], rax
	mov rax, QWORD PTR [r11+98]
	mov QWORD PTR [rdi+136], rax
	mov rax, QWORD PTR [r11+106]
	mov QWORD PTR [rdi+168], rax
	mov rax, QWORD PTR [r11+114]
	mov QWORD PTR [rdi+200], rax
	mov rax, QWORD PTR [r11+122]
	mov QWORD PTR [rdi+232], rax
	movzx eax, WORD PTR [r11+130]
	or eax, 2031616
	mov QWORD PTR [rdi+264], rax
	mov QWORD PTR [rdi+520], rdx
	mov rax, QWORD PTR [r11+132]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [r11+140]
	mov QWORD PTR [rdi+48], rax
	mov rax, QWORD PTR [r11+148]
	mov QWORD PTR [rdi+80], rax
	mov rax, QWORD PTR [r11+156]
	mov QWORD PTR [rdi+112], rax
	mov rax, QWORD PTR [r11+164]
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [r11+172]
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [r11+180]
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [r11+188]
	mov QWORD PTR [rdi+240], rax
	movzx eax, WORD PTR [r11+196]
	or eax, 2031616
	mov QWORD PTR [rdi+272], rax
	mov QWORD PTR [rdi+528], rdx
	mov rax, QWORD PTR [r11+198]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [r11+206]
	mov QWORD PTR [rdi+56], rax
	mov rax, QWORD PTR [r11+214]
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r11+222]
	mov QWORD PTR [rdi+120], rax
	mov rax, QWORD PTR [r11+230]
	mov QWORD PTR [rdi+152], rax
	mov rax, QWORD PTR [r11+238]
	mov QWORD PTR [rdi+184], rax
	mov rax, QWORD PTR [r11+246]
	mov QWORD PTR [rdi+216], rax
	mov rax, QWORD PTR [r11+254]
	mov QWORD PTR [rdi+248], rax
	movzx eax, WORD PTR [r11+262]
	or eax, 2031616
	mov QWORD PTR [rdi+280], rax
	mov QWORD PTR [rdi+536], rdx
	mov r10d, 5
20:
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
21:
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
	add r8, 136
	sub r10, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
