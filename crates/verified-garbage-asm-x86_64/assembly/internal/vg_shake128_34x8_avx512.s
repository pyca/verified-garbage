// The functions of `src/internal/vg_shake128_34x8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake128_34x8_avx512:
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
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm10, zmm19, zmm5, 150
	vpternlogq zmm10, zmm25, zmm28, 150
	vmovdqa64 zmm11, zmm1
	vpternlogq zmm11, zmm20, zmm22, 150
	vpternlogq zmm11, zmm6, zmm29, 150
	vmovdqa64 zmm12, zmm2
	vpternlogq zmm12, zmm16, zmm23, 150
	vpternlogq zmm12, zmm7, zmm30, 150
	vmovdqa64 zmm13, zmm3
	vpternlogq zmm13, zmm17, zmm24, 150
	vpternlogq zmm13, zmm26, zmm8, 150
	vmovdqa64 zmm14, zmm4
	vpternlogq zmm14, zmm18, zmm21, 150
	vpternlogq zmm14, zmm27, zmm9, 150
	vprorq zmm15, zmm11, 63
	vpternlogq zmm0, zmm14, zmm15, 150
	vpternlogq zmm19, zmm14, zmm15, 150
	vpternlogq zmm5, zmm14, zmm15, 150
	vpternlogq zmm25, zmm14, zmm15, 150
	vpternlogq zmm28, zmm14, zmm15, 150
	vprorq zmm15, zmm12, 63
	vpternlogq zmm1, zmm10, zmm15, 150
	vpternlogq zmm20, zmm10, zmm15, 150
	vpternlogq zmm22, zmm10, zmm15, 150
	vpternlogq zmm6, zmm10, zmm15, 150
	vpternlogq zmm29, zmm10, zmm15, 150
	vprorq zmm15, zmm13, 63
	vpternlogq zmm16, zmm11, zmm15, 150
	vpternlogq zmm2, zmm11, zmm15, 150
	vpternlogq zmm23, zmm11, zmm15, 150
	vpternlogq zmm7, zmm11, zmm15, 150
	vpternlogq zmm30, zmm11, zmm15, 150
	vprorq zmm15, zmm14, 63
	vpternlogq zmm17, zmm12, zmm15, 150
	vpternlogq zmm3, zmm12, zmm15, 150
	vpternlogq zmm24, zmm12, zmm15, 150
	vpternlogq zmm26, zmm12, zmm15, 150
	vpternlogq zmm8, zmm12, zmm15, 150
	vprorq zmm15, zmm10, 63
	vpternlogq zmm18, zmm13, zmm15, 150
	vpternlogq zmm21, zmm13, zmm15, 150
	vpternlogq zmm4, zmm13, zmm15, 150
	vpternlogq zmm27, zmm13, zmm15, 150
	vpternlogq zmm9, zmm13, zmm15, 150
	vmovdqa64 zmm15, zmm1
	vprorq zmm1, zmm20, 20
	vprorq zmm20, zmm21, 44
	vprorq zmm21, zmm30, 3
	vprorq zmm30, zmm4, 25
	vprorq zmm4, zmm28, 46
	vprorq zmm28, zmm16, 2
	vprorq zmm16, zmm23, 21
	vprorq zmm23, zmm24, 39
	vprorq zmm24, zmm27, 56
	vprorq zmm27, zmm8, 8
	vprorq zmm8, zmm25, 23
	vprorq zmm25, zmm18, 37
	vprorq zmm18, zmm9, 50
	vprorq zmm9, zmm29, 62
	vprorq zmm29, zmm3, 9
	vprorq zmm3, zmm6, 19
	vprorq zmm6, zmm19, 28
	vprorq zmm19, zmm17, 36
	vprorq zmm17, zmm26, 43
	vprorq zmm26, zmm7, 49
	vprorq zmm7, zmm22, 54
	vprorq zmm22, zmm2, 58
	vprorq zmm2, zmm5, 61
	vprorq zmm5, zmm15, 63
	vmovdqa64 zmm10, zmm0
	vmovdqa64 zmm11, zmm1
	vpternlogq zmm0, zmm1, zmm16, 210
	vpternlogq zmm1, zmm16, zmm17, 210
	vpternlogq zmm16, zmm17, zmm18, 210
	vpternlogq zmm17, zmm18, zmm10, 210
	vpternlogq zmm18, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm2
	vmovdqa64 zmm11, zmm3
	vpternlogq zmm2, zmm3, zmm21, 210
	vpternlogq zmm3, zmm21, zmm19, 210
	vpternlogq zmm21, zmm19, zmm20, 210
	vpternlogq zmm19, zmm20, zmm10, 210
	vpternlogq zmm20, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm4
	vmovdqa64 zmm11, zmm5
	vpternlogq zmm4, zmm5, zmm22, 210
	vpternlogq zmm5, zmm22, zmm23, 210
	vpternlogq zmm22, zmm23, zmm24, 210
	vpternlogq zmm23, zmm24, zmm10, 210
	vpternlogq zmm24, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm6
	vmovdqa64 zmm11, zmm7
	vpternlogq zmm6, zmm7, zmm26, 210
	vpternlogq zmm7, zmm26, zmm27, 210
	vpternlogq zmm26, zmm27, zmm25, 210
	vpternlogq zmm27, zmm25, zmm10, 210
	vpternlogq zmm25, zmm10, zmm11, 210
	vmovdqa64 zmm10, zmm8
	vmovdqa64 zmm11, zmm9
	vpternlogq zmm8, zmm9, zmm28, 210
	vpternlogq zmm9, zmm28, zmm29, 210
	vpternlogq zmm28, zmm29, zmm30, 210
	vpternlogq zmm29, zmm30, zmm10, 210
	vpternlogq zmm30, zmm10, zmm11, 210
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
	vpxorq zmm0, zmm0, zmm15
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
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r8+840], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r8+848], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r8+856], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r8+864], rax
	mov rax, QWORD PTR [rdi+136]
	mov QWORD PTR [r8+872], rax
	mov rax, QWORD PTR [rdi+168]
	mov QWORD PTR [r8+880], rax
	mov rax, QWORD PTR [rdi+200]
	mov QWORD PTR [r8+888], rax
	mov rax, QWORD PTR [rdi+232]
	mov QWORD PTR [r8+896], rax
	mov rax, QWORD PTR [rdi+264]
	mov QWORD PTR [r8+904], rax
	mov rax, QWORD PTR [rdi+296]
	mov QWORD PTR [r8+912], rax
	mov rax, QWORD PTR [rdi+328]
	mov QWORD PTR [r8+920], rax
	mov rax, QWORD PTR [rdi+360]
	mov QWORD PTR [r8+928], rax
	mov rax, QWORD PTR [rdi+392]
	mov QWORD PTR [r8+936], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [r8+944], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [r8+952], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [r8+960], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+968], rax
	mov rax, QWORD PTR [rdi+552]
	mov QWORD PTR [r8+976], rax
	mov rax, QWORD PTR [rdi+584]
	mov QWORD PTR [r8+984], rax
	mov rax, QWORD PTR [rdi+616]
	mov QWORD PTR [r8+992], rax
	mov rax, QWORD PTR [rdi+648]
	mov QWORD PTR [r8+1000], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r8+1680], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r8+1688], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r8+1696], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r8+1704], rax
	mov rax, QWORD PTR [rdi+144]
	mov QWORD PTR [r8+1712], rax
	mov rax, QWORD PTR [rdi+176]
	mov QWORD PTR [r8+1720], rax
	mov rax, QWORD PTR [rdi+208]
	mov QWORD PTR [r8+1728], rax
	mov rax, QWORD PTR [rdi+240]
	mov QWORD PTR [r8+1736], rax
	mov rax, QWORD PTR [rdi+272]
	mov QWORD PTR [r8+1744], rax
	mov rax, QWORD PTR [rdi+304]
	mov QWORD PTR [r8+1752], rax
	mov rax, QWORD PTR [rdi+336]
	mov QWORD PTR [r8+1760], rax
	mov rax, QWORD PTR [rdi+368]
	mov QWORD PTR [r8+1768], rax
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [r8+1776], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [r8+1784], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [r8+1792], rax
	mov rax, QWORD PTR [rdi+496]
	mov QWORD PTR [r8+1800], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+1808], rax
	mov rax, QWORD PTR [rdi+560]
	mov QWORD PTR [r8+1816], rax
	mov rax, QWORD PTR [rdi+592]
	mov QWORD PTR [r8+1824], rax
	mov rax, QWORD PTR [rdi+624]
	mov QWORD PTR [r8+1832], rax
	mov rax, QWORD PTR [rdi+656]
	mov QWORD PTR [r8+1840], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r8+2520], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r8+2528], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r8+2536], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r8+2544], rax
	mov rax, QWORD PTR [rdi+152]
	mov QWORD PTR [r8+2552], rax
	mov rax, QWORD PTR [rdi+184]
	mov QWORD PTR [r8+2560], rax
	mov rax, QWORD PTR [rdi+216]
	mov QWORD PTR [r8+2568], rax
	mov rax, QWORD PTR [rdi+248]
	mov QWORD PTR [r8+2576], rax
	mov rax, QWORD PTR [rdi+280]
	mov QWORD PTR [r8+2584], rax
	mov rax, QWORD PTR [rdi+312]
	mov QWORD PTR [r8+2592], rax
	mov rax, QWORD PTR [rdi+344]
	mov QWORD PTR [r8+2600], rax
	mov rax, QWORD PTR [rdi+376]
	mov QWORD PTR [r8+2608], rax
	mov rax, QWORD PTR [rdi+408]
	mov QWORD PTR [r8+2616], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [r8+2624], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [r8+2632], rax
	mov rax, QWORD PTR [rdi+504]
	mov QWORD PTR [r8+2640], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+2648], rax
	mov rax, QWORD PTR [rdi+568]
	mov QWORD PTR [r8+2656], rax
	mov rax, QWORD PTR [rdi+600]
	mov QWORD PTR [r8+2664], rax
	mov rax, QWORD PTR [rdi+632]
	mov QWORD PTR [r8+2672], rax
	mov rax, QWORD PTR [rdi+664]
	mov QWORD PTR [r8+2680], rax
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [r8+3360], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [r8+3368], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [r8+3376], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [r8+3384], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [r8+3392], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [r8+3400], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [r8+3408], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [r8+3416], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [r8+3424], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [r8+3432], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [r8+3440], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [r8+3448], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [r8+3456], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [r8+3464], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [r8+3472], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [r8+3480], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [r8+3488], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [r8+3496], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [r8+3504], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [r8+3512], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [r8+3520], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [r8+4200], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [r8+4208], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [r8+4216], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [r8+4224], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [r8+4232], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [r8+4240], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [r8+4248], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [r8+4256], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [r8+4264], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [r8+4272], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [r8+4280], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [r8+4288], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [r8+4296], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [r8+4304], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [r8+4312], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [r8+4320], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [r8+4328], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [r8+4336], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [r8+4344], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [r8+4352], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [r8+4360], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [r8+5040], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [r8+5048], rax
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [r8+5056], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [r8+5064], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [r8+5072], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [r8+5080], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [r8+5088], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [r8+5096], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [r8+5104], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [r8+5112], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [r8+5120], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [r8+5128], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [r8+5136], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [r8+5144], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [r8+5152], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [r8+5160], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [r8+5168], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [r8+5176], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [r8+5184], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [r8+5192], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [r8+5200], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [r8+5880], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [r8+5888], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [r8+5896], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [r8+5904], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [r8+5912], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [r8+5920], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [r8+5928], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [r8+5936], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [r8+5944], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [r8+5952], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [r8+5960], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [r8+5968], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [r8+5976], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [r8+5984], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [r8+5992], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [r8+6000], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [r8+6008], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [r8+6016], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [r8+6024], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [r8+6032], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [r8+6040], rax
	add r8, 168
	sub r10, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
