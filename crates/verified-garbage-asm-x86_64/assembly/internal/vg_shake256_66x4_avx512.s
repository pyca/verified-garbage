// The functions of `src/internal/vg_shake256_66x4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake256_66x4_avx512:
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
	vmovdqa64 ymm11, ymm1
	vmovdqa64 ymm12, ymm16
	vmovdqa64 ymm14, ymm18
	vmovdqa64 ymm13, ymm17
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm11, ymm20, ymm22, 150
	vpternlogq ymm14, ymm21, ymm4, 150
	vpternlogq ymm12, ymm2, ymm23, 150
	vpternlogq ymm11, ymm6, ymm29, 150
	vpternlogq ymm14, ymm27, ymm9, 150
	vpternlogq ymm12, ymm7, ymm30, 150
	vprorq ymm15, ymm11, 63
	vpternlogq ymm10, ymm19, ymm5, 150
	vpternlogq ymm13, ymm3, ymm24, 150
	vpternlogq ymm13, ymm26, ymm8, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpternlogq ymm25, ymm14, ymm15, 150
	vpternlogq ymm28, ymm14, ymm15, 150
	vpternlogq ymm0, ymm14, ymm15, 150
	vpternlogq ymm5, ymm14, ymm15, 150
	vpternlogq ymm19, ymm14, ymm15, 150
	vprorq ymm15, ymm12, 63
	vprorq ymm28, ymm28, 46
	vpternlogq ymm22, ymm10, ymm15, 150
	vpternlogq ymm6, ymm10, ymm15, 150
	vpternlogq ymm20, ymm10, ymm15, 150
	vpternlogq ymm29, ymm10, ymm15, 150
	vpternlogq ymm1, ymm10, ymm15, 150
	vprorq ymm15, ymm13, 63
	vpternlogq ymm7, ymm11, ymm15, 150
	vpternlogq ymm16, ymm11, ymm15, 150
	vpternlogq ymm30, ymm11, ymm15, 150
	vpternlogq ymm2, ymm11, ymm15, 150
	vpternlogq ymm23, ymm11, ymm15, 150
	vprorq ymm15, ymm14, 63
	vpternlogq ymm3, ymm12, ymm15, 150
	vpternlogq ymm24, ymm12, ymm15, 150
	vpternlogq ymm8, ymm12, ymm15, 150
	vpternlogq ymm26, ymm12, ymm15, 150
	vpternlogq ymm17, ymm12, ymm15, 150
	vprorq ymm15, ymm10, 63
	vpternlogq ymm21, ymm13, ymm15, 150
	vpternlogq ymm9, ymm13, ymm15, 150
	vprorq ymm17, ymm17, 36
	vprorq ymm26, ymm26, 43
	vprorq ymm2, ymm2, 58
	vpternlogq ymm27, ymm13, ymm15, 150
	vmovdqa64 ymm11, ymm26
	vprorq ymm27, ymm27, 56
	vprorq ymm24, ymm24, 39
	vpternlogq ymm4, ymm13, ymm15, 150
	vprorq ymm1, ymm1, 63
	vprorq ymm6, ymm6, 19
	vpternlogq ymm18, ymm13, ymm15, 150
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vprorq ymm23, ymm23, 21
	vprorq ymm20, ymm20, 20
	vmovdqa64 ymm10, ymm20
	vmovdqa64 ymm20, ymm26
	vprorq ymm5, ymm5, 61
	vprorq ymm21, ymm21, 44
	vprorq ymm9, ymm9, 50
	vprorq ymm30, ymm30, 3
	vmovdqa64 ymm26, ymm9
	vprorq ymm4, ymm4, 25
	vprorq ymm18, ymm18, 37
	vpternlogq ymm20, ymm9, ymm0, 210
	vmovdqa64 ymm13, ymm20
	vprorq ymm3, ymm3, 9
	vprorq ymm16, ymm16, 2
	vpternlogq ymm9, ymm23, ymm11, 156
	vmovdqa64 ymm12, ymm9
	vprorq ymm22, ymm22, 54
	vprorq ymm19, ymm19, 28
	vpternlogq ymm26, ymm0, ymm10, 210
	vmovdqa64 ymm14, ymm26
	vpternlogq ymm0, ymm10, ymm23, 210
	vpternlogq ymm23, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm17
	vmovdqa64 ymm10, ymm6
	vmovdqa64 ymm6, ymm17
	vmovdqa64 ymm17, ymm21
	vpternlogq ymm6, ymm21, ymm5, 210
	vpternlogq ymm21, ymm30, ymm11, 156
	vprorq ymm25, ymm25, 23
	vpternlogq ymm17, ymm5, ymm10, 210
	vpternlogq ymm5, ymm10, ymm30, 210
	vprorq ymm29, ymm29, 62
	vprorq ymm8, ymm8, 8
	vprorq ymm7, ymm7, 49
	vpternlogq ymm30, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm10, ymm1
	vmovdqa64 ymm1, ymm24
	vmovdqa64 ymm24, ymm27
	vpternlogq ymm1, ymm27, ymm28, 210
	vpternlogq ymm27, ymm2, ymm11, 156
	vpternlogq ymm24, ymm28, ymm10, 210
	vpternlogq ymm28, ymm10, ymm2, 210
	vpternlogq ymm2, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm22
	vmovdqa64 ymm10, ymm8
	vmovdqa64 ymm8, ymm18
	vpternlogq ymm8, ymm19, ymm22, 210
	vmovdqa64 ymm22, ymm10
	vpternlogq ymm22, ymm18, ymm19, 210
	vpternlogq ymm18, ymm7, ymm10, 156
	vpternlogq ymm19, ymm11, ymm7, 210
	vpternlogq ymm7, ymm11, ymm10, 198
	vmovdqa64 ymm10, ymm29
	vmovdqa64 ymm29, ymm3
	vmovdqa64 ymm11, ymm3
	vmovdqa64 ymm3, ymm4
	vpternlogq ymm3, ymm25, ymm10, 210
	vpternlogq ymm29, ymm4, ymm25, 210
	vpternlogq ymm4, ymm16, ymm11, 156
	vpternlogq ymm25, ymm10, ymm16, 210
	vpternlogq ymm16, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm17, ymm27, 150
	vpternlogq ymm11, ymm19, ymm29, 150
	vpternlogq ymm12, ymm5, ymm1, 150
	vpxorq ymm0, ymm0, ymm15
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm14, ymm21, ymm28, 150
	vprorq ymm15, ymm11, 63
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm14, ymm22, ymm16, 150
	vpternlogq ymm13, ymm30, ymm24, 150
	vpternlogq ymm12, ymm7, ymm3, 150
	vpternlogq ymm0, ymm14, ymm15, 150
	vpternlogq ymm10, ymm8, ymm4, 150
	vpternlogq ymm4, ymm14, ymm15, 150
	vpternlogq ymm2, ymm14, ymm15, 150
	vpternlogq ymm8, ymm14, ymm15, 150
	vpternlogq ymm13, ymm18, ymm25, 150
	vpternlogq ymm6, ymm14, ymm15, 150
	vprorq ymm15, ymm12, 63
	vprorq ymm2, ymm2, 61
	vpternlogq ymm27, ymm10, ymm15, 150
	vpternlogq ymm29, ymm10, ymm15, 150
	vpternlogq ymm19, ymm10, ymm15, 150
	vpternlogq ymm17, ymm10, ymm15, 150
	vpternlogq ymm23, ymm10, ymm15, 150
	vprorq ymm15, ymm13, 63
	vpternlogq ymm1, ymm11, ymm15, 150
	vpternlogq ymm9, ymm11, ymm15, 150
	vpternlogq ymm5, ymm11, ymm15, 150
	vpternlogq ymm7, ymm11, ymm15, 150
	vpternlogq ymm3, ymm11, ymm15, 150
	vprorq ymm15, ymm14, 63
	vpternlogq ymm20, ymm12, ymm15, 150
	vpternlogq ymm24, ymm12, ymm15, 150
	vpternlogq ymm25, ymm12, ymm15, 150
	vpternlogq ymm30, ymm12, ymm15, 150
	vpternlogq ymm18, ymm12, ymm15, 150
	vprorq ymm15, ymm10, 63
	vpternlogq ymm16, ymm13, ymm15, 150
	vprorq ymm18, ymm18, 43
	vpternlogq ymm21, ymm13, ymm15, 150
	vmovdqa64 ymm11, ymm18
	vprorq ymm16, ymm16, 50
	vprorq ymm1, ymm1, 21
	vpternlogq ymm22, ymm13, ymm15, 150
	vpternlogq ymm28, ymm13, ymm15, 150
	vprorq ymm17, ymm17, 20
	vprorq ymm5, ymm5, 58
	vmovdqa64 ymm10, ymm17
	vmovdqa64 ymm17, ymm18
	vmovdqa64 ymm18, ymm16
	vprorq ymm20, ymm20, 36
	vprorq ymm3, ymm3, 3
	vpternlogq ymm26, ymm13, ymm15, 150
	vprorq ymm24, ymm24, 39
	vprorq ymm22, ymm22, 56
	vpternlogq ymm17, ymm16, ymm0, 210
	vprorq ymm19, ymm19, 19
	vprorq ymm7, ymm7, 49
	vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
	vprorq ymm23, ymm23, 63
	vprorq ymm28, ymm28, 25
	vpternlogq ymm18, ymm0, ymm10, 210
	vpternlogq ymm0, ymm10, ymm1, 210
	vprorq ymm27, ymm27, 54
	vprorq ymm21, ymm21, 44
	vprorq ymm9, ymm9, 2
	vprorq ymm26, ymm26, 37
	vpternlogq ymm16, ymm1, ymm11, 156
	vprorq ymm25, ymm25, 8
	vprorq ymm30, ymm30, 9
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm8, ymm8, 23
	vprorq ymm29, ymm29, 62
	vpternlogq ymm1, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm20
	vmovdqa64 ymm10, ymm19
	vmovdqa64 ymm19, ymm20
	vmovdqa64 ymm20, ymm21
	vprorq ymm4, ymm4, 46
	vprorq ymm6, ymm6, 28
	vpternlogq ymm20, ymm2, ymm10, 210
	vpternlogq ymm19, ymm21, ymm2, 210
	vpternlogq ymm2, ymm10, ymm3, 210
	vpternlogq ymm21, ymm3, ymm11, 156
	vpternlogq ymm3, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm10, ymm23
	vmovdqa64 ymm23, ymm24
	vmovdqa64 ymm24, ymm22
	vpternlogq ymm23, ymm22, ymm4, 210
	vpternlogq ymm22, ymm5, ymm11, 156
	vpternlogq ymm24, ymm4, ymm10, 210
	vpternlogq ymm4, ymm10, ymm5, 210
	vpternlogq ymm5, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm27
	vmovdqa64 ymm10, ymm25
	vmovdqa64 ymm25, ymm26
	vpternlogq ymm25, ymm6, ymm27, 210
	vmovdqa64 ymm27, ymm10
	vpternlogq ymm27, ymm26, ymm6, 210
	vpternlogq ymm6, ymm11, ymm7, 210
	vpternlogq ymm26, ymm7, ymm10, 156
	vpternlogq ymm7, ymm11, ymm10, 198
	vmovdqa64 ymm11, ymm30
	vmovdqa64 ymm10, ymm29
	vmovdqa64 ymm29, ymm30
	vmovdqa64 ymm30, ymm28
	vpternlogq ymm30, ymm8, ymm10, 210
	vpternlogq ymm29, ymm28, ymm8, 210
	vpternlogq ymm28, ymm9, ymm11, 156
	vpternlogq ymm8, ymm10, ymm9, 210
	vpternlogq ymm9, ymm10, ymm11, 198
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
