// The functions of `src/internal/vg_shake256_66x8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake256_66x8_avx512:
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
	mov rax, QWORD PTR [r11+264]
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [r11+272]
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [r11+280]
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [r11+288]
	mov QWORD PTR [rdi+896], rax
	mov rax, QWORD PTR [r11+296]
	mov QWORD PTR [rdi+928], rax
	mov rax, QWORD PTR [r11+304]
	mov QWORD PTR [rdi+960], rax
	mov rax, QWORD PTR [r11+312]
	mov QWORD PTR [rdi+992], rax
	mov rax, QWORD PTR [r11+320]
	mov QWORD PTR [rdi+1024], rax
	movzx eax, WORD PTR [r11+328]
	or eax, 2031616
	mov QWORD PTR [rdi+1056], rax
	mov QWORD PTR [rdi+1312], rdx
	mov rax, QWORD PTR [r11+330]
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [r11+338]
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [r11+346]
	mov QWORD PTR [rdi+872], rax
	mov rax, QWORD PTR [r11+354]
	mov QWORD PTR [rdi+904], rax
	mov rax, QWORD PTR [r11+362]
	mov QWORD PTR [rdi+936], rax
	mov rax, QWORD PTR [r11+370]
	mov QWORD PTR [rdi+968], rax
	mov rax, QWORD PTR [r11+378]
	mov QWORD PTR [rdi+1000], rax
	mov rax, QWORD PTR [r11+386]
	mov QWORD PTR [rdi+1032], rax
	movzx eax, WORD PTR [r11+394]
	or eax, 2031616
	mov QWORD PTR [rdi+1064], rax
	mov QWORD PTR [rdi+1320], rdx
	mov rax, QWORD PTR [r11+396]
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [r11+404]
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [r11+412]
	mov QWORD PTR [rdi+880], rax
	mov rax, QWORD PTR [r11+420]
	mov QWORD PTR [rdi+912], rax
	mov rax, QWORD PTR [r11+428]
	mov QWORD PTR [rdi+944], rax
	mov rax, QWORD PTR [r11+436]
	mov QWORD PTR [rdi+976], rax
	mov rax, QWORD PTR [r11+444]
	mov QWORD PTR [rdi+1008], rax
	mov rax, QWORD PTR [r11+452]
	mov QWORD PTR [rdi+1040], rax
	movzx eax, WORD PTR [r11+460]
	or eax, 2031616
	mov QWORD PTR [rdi+1072], rax
	mov QWORD PTR [rdi+1328], rdx
	mov rax, QWORD PTR [r11+462]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [r11+470]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [r11+478]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [r11+486]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [r11+494]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [r11+502]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [r11+510]
	mov QWORD PTR [rdi+1016], rax
	mov rax, QWORD PTR [r11+518]
	mov QWORD PTR [rdi+1048], rax
	movzx eax, WORD PTR [r11+526]
	or eax, 2031616
	mov QWORD PTR [rdi+1080], rax
	mov QWORD PTR [rdi+1336], rdx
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
	mov rax, QWORD PTR [rdi+800]
	mov QWORD PTR [r8+2720], rax
	mov rax, QWORD PTR [rdi+832]
	mov QWORD PTR [r8+2728], rax
	mov rax, QWORD PTR [rdi+864]
	mov QWORD PTR [r8+2736], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [r8+2744], rax
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [r8+2752], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [r8+2760], rax
	mov rax, QWORD PTR [rdi+992]
	mov QWORD PTR [r8+2768], rax
	mov rax, QWORD PTR [rdi+1024]
	mov QWORD PTR [r8+2776], rax
	mov rax, QWORD PTR [rdi+1056]
	mov QWORD PTR [r8+2784], rax
	mov rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [r8+2792], rax
	mov rax, QWORD PTR [rdi+1120]
	mov QWORD PTR [r8+2800], rax
	mov rax, QWORD PTR [rdi+1152]
	mov QWORD PTR [r8+2808], rax
	mov rax, QWORD PTR [rdi+1184]
	mov QWORD PTR [r8+2816], rax
	mov rax, QWORD PTR [rdi+1216]
	mov QWORD PTR [r8+2824], rax
	mov rax, QWORD PTR [rdi+1248]
	mov QWORD PTR [r8+2832], rax
	mov rax, QWORD PTR [rdi+1280]
	mov QWORD PTR [r8+2840], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [r8+2848], rax
	mov rax, QWORD PTR [rdi+808]
	mov QWORD PTR [r8+3400], rax
	mov rax, QWORD PTR [rdi+840]
	mov QWORD PTR [r8+3408], rax
	mov rax, QWORD PTR [rdi+872]
	mov QWORD PTR [r8+3416], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [r8+3424], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [r8+3432], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [r8+3440], rax
	mov rax, QWORD PTR [rdi+1000]
	mov QWORD PTR [r8+3448], rax
	mov rax, QWORD PTR [rdi+1032]
	mov QWORD PTR [r8+3456], rax
	mov rax, QWORD PTR [rdi+1064]
	mov QWORD PTR [r8+3464], rax
	mov rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [r8+3472], rax
	mov rax, QWORD PTR [rdi+1128]
	mov QWORD PTR [r8+3480], rax
	mov rax, QWORD PTR [rdi+1160]
	mov QWORD PTR [r8+3488], rax
	mov rax, QWORD PTR [rdi+1192]
	mov QWORD PTR [r8+3496], rax
	mov rax, QWORD PTR [rdi+1224]
	mov QWORD PTR [r8+3504], rax
	mov rax, QWORD PTR [rdi+1256]
	mov QWORD PTR [r8+3512], rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [r8+3520], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [r8+3528], rax
	mov rax, QWORD PTR [rdi+816]
	mov QWORD PTR [r8+4080], rax
	mov rax, QWORD PTR [rdi+848]
	mov QWORD PTR [r8+4088], rax
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [r8+4096], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [r8+4104], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [r8+4112], rax
	mov rax, QWORD PTR [rdi+976]
	mov QWORD PTR [r8+4120], rax
	mov rax, QWORD PTR [rdi+1008]
	mov QWORD PTR [r8+4128], rax
	mov rax, QWORD PTR [rdi+1040]
	mov QWORD PTR [r8+4136], rax
	mov rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [r8+4144], rax
	mov rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [r8+4152], rax
	mov rax, QWORD PTR [rdi+1136]
	mov QWORD PTR [r8+4160], rax
	mov rax, QWORD PTR [rdi+1168]
	mov QWORD PTR [r8+4168], rax
	mov rax, QWORD PTR [rdi+1200]
	mov QWORD PTR [r8+4176], rax
	mov rax, QWORD PTR [rdi+1232]
	mov QWORD PTR [r8+4184], rax
	mov rax, QWORD PTR [rdi+1264]
	mov QWORD PTR [r8+4192], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [r8+4200], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [r8+4208], rax
	mov rax, QWORD PTR [rdi+824]
	mov QWORD PTR [r8+4760], rax
	mov rax, QWORD PTR [rdi+856]
	mov QWORD PTR [r8+4768], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [r8+4776], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [r8+4784], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [r8+4792], rax
	mov rax, QWORD PTR [rdi+984]
	mov QWORD PTR [r8+4800], rax
	mov rax, QWORD PTR [rdi+1016]
	mov QWORD PTR [r8+4808], rax
	mov rax, QWORD PTR [rdi+1048]
	mov QWORD PTR [r8+4816], rax
	mov rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [r8+4824], rax
	mov rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [r8+4832], rax
	mov rax, QWORD PTR [rdi+1144]
	mov QWORD PTR [r8+4840], rax
	mov rax, QWORD PTR [rdi+1176]
	mov QWORD PTR [r8+4848], rax
	mov rax, QWORD PTR [rdi+1208]
	mov QWORD PTR [r8+4856], rax
	mov rax, QWORD PTR [rdi+1240]
	mov QWORD PTR [r8+4864], rax
	mov rax, QWORD PTR [rdi+1272]
	mov QWORD PTR [r8+4872], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [r8+4880], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [r8+4888], rax
	add r8, 136
	sub r10, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
