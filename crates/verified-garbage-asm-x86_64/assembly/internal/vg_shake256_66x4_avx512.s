// The functions of `src/internal/vg_shake256_66x4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake256_66x4_avx512:
	.cfi_startproc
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
	vmovdqa ymm10, ymm0
	vpternlogq ymm10, ymm19, ymm5, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vmovdqa ymm11, ymm1
	vpternlogq ymm11, ymm20, ymm22, 150
	vpternlogq ymm11, ymm6, ymm29, 150
	vmovdqa ymm12, ymm2
	vpternlogq ymm12, ymm16, ymm23, 150
	vpternlogq ymm12, ymm7, ymm30, 150
	vmovdqa ymm13, ymm3
	vpternlogq ymm13, ymm17, ymm24, 150
	vpternlogq ymm13, ymm26, ymm8, 150
	vmovdqa ymm14, ymm4
	vpternlogq ymm14, ymm18, ymm21, 150
	vpternlogq ymm14, ymm27, ymm9, 150
	vprorq ymm15, ymm11, 63
	vpternlogq ymm0, ymm14, ymm15, 150
	vpternlogq ymm19, ymm14, ymm15, 150
	vpternlogq ymm5, ymm14, ymm15, 150
	vpternlogq ymm25, ymm14, ymm15, 150
	vpternlogq ymm28, ymm14, ymm15, 150
	vprorq ymm15, ymm12, 63
	vpternlogq ymm1, ymm10, ymm15, 150
	vpternlogq ymm20, ymm10, ymm15, 150
	vpternlogq ymm22, ymm10, ymm15, 150
	vpternlogq ymm6, ymm10, ymm15, 150
	vpternlogq ymm29, ymm10, ymm15, 150
	vprorq ymm15, ymm13, 63
	vpternlogq ymm16, ymm11, ymm15, 150
	vpternlogq ymm2, ymm11, ymm15, 150
	vpternlogq ymm23, ymm11, ymm15, 150
	vpternlogq ymm7, ymm11, ymm15, 150
	vpternlogq ymm30, ymm11, ymm15, 150
	vprorq ymm15, ymm14, 63
	vpternlogq ymm17, ymm12, ymm15, 150
	vpternlogq ymm3, ymm12, ymm15, 150
	vpternlogq ymm24, ymm12, ymm15, 150
	vpternlogq ymm26, ymm12, ymm15, 150
	vpternlogq ymm8, ymm12, ymm15, 150
	vprorq ymm15, ymm10, 63
	vpternlogq ymm18, ymm13, ymm15, 150
	vpternlogq ymm21, ymm13, ymm15, 150
	vpternlogq ymm4, ymm13, ymm15, 150
	vpternlogq ymm27, ymm13, ymm15, 150
	vpternlogq ymm9, ymm13, ymm15, 150
	vmovdqa ymm15, ymm1
	vprorq ymm1, ymm20, 20
	vprorq ymm20, ymm21, 44
	vprorq ymm21, ymm30, 3
	vprorq ymm30, ymm4, 25
	vprorq ymm4, ymm28, 46
	vprorq ymm28, ymm16, 2
	vprorq ymm16, ymm23, 21
	vprorq ymm23, ymm24, 39
	vprorq ymm24, ymm27, 56
	vprorq ymm27, ymm8, 8
	vprorq ymm8, ymm25, 23
	vprorq ymm25, ymm18, 37
	vprorq ymm18, ymm9, 50
	vprorq ymm9, ymm29, 62
	vprorq ymm29, ymm3, 9
	vprorq ymm3, ymm6, 19
	vprorq ymm6, ymm19, 28
	vprorq ymm19, ymm17, 36
	vprorq ymm17, ymm26, 43
	vprorq ymm26, ymm7, 49
	vprorq ymm7, ymm22, 54
	vprorq ymm22, ymm2, 58
	vprorq ymm2, ymm5, 61
	vprorq ymm5, ymm15, 63
	vmovdqa ymm10, ymm0
	vmovdqa ymm11, ymm1
	vpternlogq ymm0, ymm1, ymm16, 210
	vpternlogq ymm1, ymm16, ymm17, 210
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm17, ymm18, ymm10, 210
	vpternlogq ymm18, ymm10, ymm11, 210
	vmovdqa ymm10, ymm2
	vmovdqa ymm11, ymm3
	vpternlogq ymm2, ymm3, ymm21, 210
	vpternlogq ymm3, ymm21, ymm19, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm10, 210
	vpternlogq ymm20, ymm10, ymm11, 210
	vmovdqa ymm10, ymm4
	vmovdqa ymm11, ymm5
	vpternlogq ymm4, ymm5, ymm22, 210
	vpternlogq ymm5, ymm22, ymm23, 210
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm10, 210
	vpternlogq ymm24, ymm10, ymm11, 210
	vmovdqa ymm10, ymm6
	vmovdqa ymm11, ymm7
	vpternlogq ymm6, ymm7, ymm26, 210
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vpternlogq ymm27, ymm25, ymm10, 210
	vpternlogq ymm25, ymm10, ymm11, 210
	vmovdqa ymm10, ymm8
	vmovdqa ymm11, ymm9
	vpternlogq ymm8, ymm9, ymm28, 210
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm29, ymm30, ymm10, 210
	vpternlogq ymm30, ymm10, ymm11, 210
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vpxorq ymm0, ymm0, ymm15
	add rdx, 32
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
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rdi+256]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r8+680], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r8+688], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r8+696], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r8+704], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [r8+712], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [r8+720], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [r8+728], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [r8+736], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [r8+744], rax
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [r8+752], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [r8+760], rax
	mov rax, QWORD PTR [rdi+360]
	mov QWORD PTR [r8+768], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [r8+776], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [r8+784], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [r8+792], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [r8+800], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+808], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r8+1360], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r8+1368], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r8+1376], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r8+1384], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [r8+1392], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [r8+1400], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [r8+1408], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [r8+1416], rax
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [r8+1424], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [r8+1432], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [r8+1440], rax
	mov rax, QWORD PTR [rdi+368]
	mov QWORD PTR [r8+1448], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [r8+1456], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [r8+1464], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [r8+1472], rax
	mov rax, QWORD PTR [rdi+496]
	mov QWORD PTR [r8+1480], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+1488], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r8+2040], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r8+2048], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r8+2056], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r8+2064], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [r8+2072], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [r8+2080], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [r8+2088], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [r8+2096], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [r8+2104], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [r8+2112], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [r8+2120], rax
	mov rax, QWORD PTR [rdi+376]
	mov QWORD PTR [r8+2128], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [r8+2136], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [r8+2144], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [r8+2152], rax
	mov rax, QWORD PTR [rdi+504]
	mov QWORD PTR [r8+2160], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+2168], rax
	add r8, 136
	sub r10, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
