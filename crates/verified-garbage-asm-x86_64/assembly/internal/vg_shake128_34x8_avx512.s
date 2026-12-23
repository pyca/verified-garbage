// The functions of `src/internal/vg_shake128_34x8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake128_34x8_avx512:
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
	movabs rdx, -9223372036854775808
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rdi+32], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rdi+96], rax
	movzx eax, WORD PTR [r11+32]
	or eax, 2031616
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+640], rdx
	mov rax, QWORD PTR [r11+34]
	mov QWORD PTR [rdi+8], rax
	mov rax, QWORD PTR [r11+42]
	mov QWORD PTR [rdi+40], rax
	mov rax, QWORD PTR [r11+50]
	mov QWORD PTR [rdi+72], rax
	mov rax, QWORD PTR [r11+58]
	mov QWORD PTR [rdi+104], rax
	movzx eax, WORD PTR [r11+66]
	or eax, 2031616
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+648], rdx
	mov rax, QWORD PTR [r11+68]
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [r11+76]
	mov QWORD PTR [rdi+48], rax
	mov rax, QWORD PTR [r11+84]
	mov QWORD PTR [rdi+80], rax
	mov rax, QWORD PTR [r11+92]
	mov QWORD PTR [rdi+112], rax
	movzx eax, WORD PTR [r11+100]
	or eax, 2031616
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+656], rdx
	mov rax, QWORD PTR [r11+102]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [r11+110]
	mov QWORD PTR [rdi+56], rax
	mov rax, QWORD PTR [r11+118]
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r11+126]
	mov QWORD PTR [rdi+120], rax
	movzx eax, WORD PTR [r11+134]
	or eax, 2031616
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+664], rdx
	mov rax, QWORD PTR [r11+136]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [r11+144]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [r11+152]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [r11+160]
	mov QWORD PTR [rdi+896], rax
	movzx eax, WORD PTR [r11+168]
	or eax, 2031616
	mov QWORD PTR [rdi+928], rax
	mov QWORD PTR [rdi+1440], rdx
	mov rax, QWORD PTR [r11+170]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [r11+178]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [r11+186]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [r11+194]
	mov QWORD PTR [rdi+904], rax
	movzx eax, WORD PTR [r11+202]
	or eax, 2031616
	mov QWORD PTR [rdi+936], rax
	mov QWORD PTR [rdi+1448], rdx
	mov rax, QWORD PTR [r11+204]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [r11+212]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [r11+220]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [r11+228]
	mov QWORD PTR [rdi+912], rax
	movzx eax, WORD PTR [r11+236]
	or eax, 2031616
	mov QWORD PTR [rdi+944], rax
	mov QWORD PTR [rdi+1456], rdx
	mov rax, QWORD PTR [r11+238]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [r11+246]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [r11+254]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [r11+262]
	mov QWORD PTR [rdi+920], rax
	movzx eax, WORD PTR [r11+270]
	or eax, 2031616
	mov QWORD PTR [rdi+952], rax
	mov QWORD PTR [rdi+1464], rdx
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
	vmovdqa64 zmm11, zmm1
	vmovdqa64 zmm12, zmm16
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm13, zmm17
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm11, zmm20, zmm22, 150
	vpternlogq zmm14, zmm21, zmm4, 150
	vpternlogq zmm12, zmm2, zmm23, 150
	vpternlogq zmm11, zmm6, zmm29, 150
	vpternlogq zmm14, zmm27, zmm9, 150
	vpternlogq zmm12, zmm7, zmm30, 150
	vprorq zmm15, zmm11, 63
	vpternlogq zmm10, zmm19, zmm5, 150
	vpternlogq zmm13, zmm3, zmm24, 150
	vpternlogq zmm13, zmm26, zmm8, 150
	vpternlogq zmm10, zmm25, zmm28, 150
	vpternlogq zmm25, zmm14, zmm15, 150
	vpternlogq zmm28, zmm14, zmm15, 150
	vpternlogq zmm0, zmm14, zmm15, 150
	vpternlogq zmm5, zmm14, zmm15, 150
	vpternlogq zmm19, zmm14, zmm15, 150
	vprorq zmm15, zmm12, 63
	vprorq zmm28, zmm28, 46
	vpternlogq zmm22, zmm10, zmm15, 150
	vpternlogq zmm6, zmm10, zmm15, 150
	vpternlogq zmm20, zmm10, zmm15, 150
	vpternlogq zmm29, zmm10, zmm15, 150
	vpternlogq zmm1, zmm10, zmm15, 150
	vprorq zmm15, zmm13, 63
	vpternlogq zmm7, zmm11, zmm15, 150
	vpternlogq zmm16, zmm11, zmm15, 150
	vpternlogq zmm30, zmm11, zmm15, 150
	vpternlogq zmm2, zmm11, zmm15, 150
	vpternlogq zmm23, zmm11, zmm15, 150
	vprorq zmm15, zmm14, 63
	vpternlogq zmm3, zmm12, zmm15, 150
	vpternlogq zmm24, zmm12, zmm15, 150
	vpternlogq zmm8, zmm12, zmm15, 150
	vpternlogq zmm26, zmm12, zmm15, 150
	vpternlogq zmm17, zmm12, zmm15, 150
	vprorq zmm15, zmm10, 63
	vpternlogq zmm21, zmm13, zmm15, 150
	vpternlogq zmm9, zmm13, zmm15, 150
	vprorq zmm17, zmm17, 36
	vprorq zmm26, zmm26, 43
	vprorq zmm2, zmm2, 58
	vpternlogq zmm27, zmm13, zmm15, 150
	vmovdqa64 zmm11, zmm26
	vprorq zmm27, zmm27, 56
	vprorq zmm24, zmm24, 39
	vpternlogq zmm4, zmm13, zmm15, 150
	vprorq zmm1, zmm1, 63
	vprorq zmm6, zmm6, 19
	vpternlogq zmm18, zmm13, zmm15, 150
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
	vprorq zmm23, zmm23, 21
	vprorq zmm20, zmm20, 20
	vmovdqa64 zmm10, zmm20
	vmovdqa64 zmm20, zmm26
	vprorq zmm5, zmm5, 61
	vprorq zmm21, zmm21, 44
	vprorq zmm9, zmm9, 50
	vprorq zmm30, zmm30, 3
	vmovdqa64 zmm26, zmm9
	vprorq zmm4, zmm4, 25
	vprorq zmm18, zmm18, 37
	vpternlogq zmm20, zmm9, zmm0, 210
	vmovdqa64 zmm13, zmm20
	vprorq zmm3, zmm3, 9
	vprorq zmm16, zmm16, 2
	vpternlogq zmm9, zmm23, zmm11, 156
	vmovdqa64 zmm12, zmm9
	vprorq zmm22, zmm22, 54
	vprorq zmm19, zmm19, 28
	vpternlogq zmm26, zmm0, zmm10, 210
	vmovdqa64 zmm14, zmm26
	vpternlogq zmm0, zmm10, zmm23, 210
	vpternlogq zmm23, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm17
	vmovdqa64 zmm10, zmm6
	vmovdqa64 zmm6, zmm17
	vmovdqa64 zmm17, zmm21
	vpternlogq zmm6, zmm21, zmm5, 210
	vpternlogq zmm21, zmm30, zmm11, 156
	vprorq zmm25, zmm25, 23
	vpternlogq zmm17, zmm5, zmm10, 210
	vpternlogq zmm5, zmm10, zmm30, 210
	vprorq zmm29, zmm29, 62
	vprorq zmm8, zmm8, 8
	vprorq zmm7, zmm7, 49
	vpternlogq zmm30, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm24
	vmovdqa64 zmm10, zmm1
	vmovdqa64 zmm1, zmm24
	vmovdqa64 zmm24, zmm27
	vpternlogq zmm1, zmm27, zmm28, 210
	vpternlogq zmm27, zmm2, zmm11, 156
	vpternlogq zmm24, zmm28, zmm10, 210
	vpternlogq zmm28, zmm10, zmm2, 210
	vpternlogq zmm2, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm22
	vmovdqa64 zmm10, zmm8
	vmovdqa64 zmm8, zmm18
	vpternlogq zmm8, zmm19, zmm22, 210
	vmovdqa64 zmm22, zmm10
	vpternlogq zmm22, zmm18, zmm19, 210
	vpternlogq zmm18, zmm7, zmm10, 156
	vpternlogq zmm19, zmm11, zmm7, 210
	vpternlogq zmm7, zmm11, zmm10, 198
	vmovdqa64 zmm10, zmm29
	vmovdqa64 zmm29, zmm3
	vmovdqa64 zmm11, zmm3
	vmovdqa64 zmm3, zmm4
	vpternlogq zmm3, zmm25, zmm10, 210
	vpternlogq zmm29, zmm4, zmm25, 210
	vpternlogq zmm4, zmm16, zmm11, 156
	vpternlogq zmm25, zmm10, zmm16, 210
	vpternlogq zmm16, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm17, zmm27, 150
	vpternlogq zmm11, zmm19, zmm29, 150
	vpternlogq zmm12, zmm5, zmm1, 150
	vpxorq zmm0, zmm0, zmm15
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm14, zmm21, zmm28, 150
	vprorq zmm15, zmm11, 63
	vpternlogq zmm10, zmm6, zmm2, 150
	vpternlogq zmm14, zmm22, zmm16, 150
	vpternlogq zmm13, zmm30, zmm24, 150
	vpternlogq zmm12, zmm7, zmm3, 150
	vpternlogq zmm0, zmm14, zmm15, 150
	vpternlogq zmm10, zmm8, zmm4, 150
	vpternlogq zmm4, zmm14, zmm15, 150
	vpternlogq zmm2, zmm14, zmm15, 150
	vpternlogq zmm8, zmm14, zmm15, 150
	vpternlogq zmm13, zmm18, zmm25, 150
	vpternlogq zmm6, zmm14, zmm15, 150
	vprorq zmm15, zmm12, 63
	vprorq zmm2, zmm2, 61
	vpternlogq zmm27, zmm10, zmm15, 150
	vpternlogq zmm29, zmm10, zmm15, 150
	vpternlogq zmm19, zmm10, zmm15, 150
	vpternlogq zmm17, zmm10, zmm15, 150
	vpternlogq zmm23, zmm10, zmm15, 150
	vprorq zmm15, zmm13, 63
	vpternlogq zmm1, zmm11, zmm15, 150
	vpternlogq zmm9, zmm11, zmm15, 150
	vpternlogq zmm5, zmm11, zmm15, 150
	vpternlogq zmm7, zmm11, zmm15, 150
	vpternlogq zmm3, zmm11, zmm15, 150
	vprorq zmm15, zmm14, 63
	vpternlogq zmm20, zmm12, zmm15, 150
	vpternlogq zmm24, zmm12, zmm15, 150
	vpternlogq zmm25, zmm12, zmm15, 150
	vpternlogq zmm30, zmm12, zmm15, 150
	vpternlogq zmm18, zmm12, zmm15, 150
	vprorq zmm15, zmm10, 63
	vpternlogq zmm16, zmm13, zmm15, 150
	vprorq zmm18, zmm18, 43
	vpternlogq zmm21, zmm13, zmm15, 150
	vmovdqa64 zmm11, zmm18
	vprorq zmm16, zmm16, 50
	vprorq zmm1, zmm1, 21
	vpternlogq zmm22, zmm13, zmm15, 150
	vpternlogq zmm28, zmm13, zmm15, 150
	vprorq zmm17, zmm17, 20
	vprorq zmm5, zmm5, 58
	vmovdqa64 zmm10, zmm17
	vmovdqa64 zmm17, zmm18
	vmovdqa64 zmm18, zmm16
	vprorq zmm20, zmm20, 36
	vprorq zmm3, zmm3, 3
	vpternlogq zmm26, zmm13, zmm15, 150
	vprorq zmm24, zmm24, 39
	vprorq zmm22, zmm22, 56
	vpternlogq zmm17, zmm16, zmm0, 210
	vprorq zmm19, zmm19, 19
	vprorq zmm7, zmm7, 49
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx+32]
	vprorq zmm23, zmm23, 63
	vprorq zmm28, zmm28, 25
	vpternlogq zmm18, zmm0, zmm10, 210
	vpternlogq zmm0, zmm10, zmm1, 210
	vprorq zmm27, zmm27, 54
	vprorq zmm21, zmm21, 44
	vprorq zmm9, zmm9, 2
	vprorq zmm26, zmm26, 37
	vpternlogq zmm16, zmm1, zmm11, 156
	vprorq zmm25, zmm25, 8
	vprorq zmm30, zmm30, 9
	vpxorq zmm0, zmm0, zmm15
	vprorq zmm8, zmm8, 23
	vprorq zmm29, zmm29, 62
	vpternlogq zmm1, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm20
	vmovdqa64 zmm10, zmm19
	vmovdqa64 zmm19, zmm20
	vmovdqa64 zmm20, zmm21
	vprorq zmm4, zmm4, 46
	vprorq zmm6, zmm6, 28
	vpternlogq zmm20, zmm2, zmm10, 210
	vpternlogq zmm19, zmm21, zmm2, 210
	vpternlogq zmm2, zmm10, zmm3, 210
	vpternlogq zmm21, zmm3, zmm11, 156
	vpternlogq zmm3, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm24
	vmovdqa64 zmm10, zmm23
	vmovdqa64 zmm23, zmm24
	vmovdqa64 zmm24, zmm22
	vpternlogq zmm23, zmm22, zmm4, 210
	vpternlogq zmm22, zmm5, zmm11, 156
	vpternlogq zmm24, zmm4, zmm10, 210
	vpternlogq zmm4, zmm10, zmm5, 210
	vpternlogq zmm5, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm27
	vmovdqa64 zmm10, zmm25
	vmovdqa64 zmm25, zmm26
	vpternlogq zmm25, zmm6, zmm27, 210
	vmovdqa64 zmm27, zmm10
	vpternlogq zmm27, zmm26, zmm6, 210
	vpternlogq zmm6, zmm11, zmm7, 210
	vpternlogq zmm26, zmm7, zmm10, 156
	vpternlogq zmm7, zmm11, zmm10, 198
	vmovdqa64 zmm11, zmm30
	vmovdqa64 zmm10, zmm29
	vmovdqa64 zmm29, zmm30
	vmovdqa64 zmm30, zmm28
	vpternlogq zmm30, zmm8, zmm10, 210
	vpternlogq zmm29, zmm28, zmm8, 210
	vpternlogq zmm28, zmm9, zmm11, 156
	vpternlogq zmm8, zmm10, zmm9, 210
	vpternlogq zmm9, zmm10, zmm11, 198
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
	vmovdqu YMMWORD PTR [r8+1680], ymm2
	vmovdqu YMMWORD PTR [r8+840], ymm3
	vmovdqu YMMWORD PTR [r8+2520], ymm0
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
	vmovdqu YMMWORD PTR [r8+1712], ymm2
	vmovdqu YMMWORD PTR [r8+872], ymm3
	vmovdqu YMMWORD PTR [r8+2552], ymm0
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
	vmovdqu YMMWORD PTR [r8+1744], ymm2
	vmovdqu YMMWORD PTR [r8+904], ymm3
	vmovdqu YMMWORD PTR [r8+2584], ymm0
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
	vmovdqu YMMWORD PTR [r8+1776], ymm2
	vmovdqu YMMWORD PTR [r8+936], ymm3
	vmovdqu YMMWORD PTR [r8+2616], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+512]
	vmovdqu ymm1, YMMWORD PTR [rdi+576]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+544]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+544]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+608]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+608]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+128], ymm4
	vmovdqu YMMWORD PTR [r8+1808], ymm2
	vmovdqu YMMWORD PTR [r8+968], ymm3
	vmovdqu YMMWORD PTR [r8+2648], ymm0
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [r8+1000], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [r8+1840], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [r8+2680], rax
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
	vmovdqu YMMWORD PTR [r8+3360], ymm4
	vmovdqu YMMWORD PTR [r8+5040], ymm2
	vmovdqu YMMWORD PTR [r8+4200], ymm3
	vmovdqu YMMWORD PTR [r8+5880], ymm0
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
	vmovdqu YMMWORD PTR [r8+3392], ymm4
	vmovdqu YMMWORD PTR [r8+5072], ymm2
	vmovdqu YMMWORD PTR [r8+4232], ymm3
	vmovdqu YMMWORD PTR [r8+5912], ymm0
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
	vmovdqu YMMWORD PTR [r8+3424], ymm4
	vmovdqu YMMWORD PTR [r8+5104], ymm2
	vmovdqu YMMWORD PTR [r8+4264], ymm3
	vmovdqu YMMWORD PTR [r8+5944], ymm0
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
	vmovdqu YMMWORD PTR [r8+3456], ymm4
	vmovdqu YMMWORD PTR [r8+5136], ymm2
	vmovdqu YMMWORD PTR [r8+4296], ymm3
	vmovdqu YMMWORD PTR [r8+5976], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+1312]
	vmovdqu ymm1, YMMWORD PTR [rdi+1376]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdi+1344]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdi+1344]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdi+1408]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdi+1408]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8+3488], ymm4
	vmovdqu YMMWORD PTR [r8+5168], ymm2
	vmovdqu YMMWORD PTR [r8+4328], ymm3
	vmovdqu YMMWORD PTR [r8+6008], ymm0
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [r8+3520], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [r8+4360], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [r8+5200], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [r8+6040], rax
	add r8, 168
	sub r10, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
