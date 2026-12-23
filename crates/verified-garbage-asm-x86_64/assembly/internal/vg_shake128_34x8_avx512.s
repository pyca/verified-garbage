// The functions of `src/internal/vg_shake128_34x8_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_shake128_34x8_avx512:
	mov r11, rdi
	mov r10, r8
	mov r8, rsi
	mov rdi, rdx
	mov rsi, rcx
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
	mov r11, r10
	cmp r9, 5
	jne 20f
	jmp 21f
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+32], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+64], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+96], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [rdi+128], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+192], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [rdi+224], rax
	mov rax, QWORD PTR [rsi+64]
	mov QWORD PTR [rdi+256], rax
	mov rax, QWORD PTR [rsi+72]
	mov QWORD PTR [rdi+288], rax
	mov rax, QWORD PTR [rsi+80]
	mov QWORD PTR [rdi+320], rax
	mov rax, QWORD PTR [rsi+88]
	mov QWORD PTR [rdi+352], rax
	mov rax, QWORD PTR [rsi+96]
	mov QWORD PTR [rdi+384], rax
	mov rax, QWORD PTR [rsi+104]
	mov QWORD PTR [rdi+416], rax
	mov rax, QWORD PTR [rsi+112]
	mov QWORD PTR [rdi+448], rax
	mov rax, QWORD PTR [rsi+120]
	mov QWORD PTR [rdi+480], rax
	mov rax, QWORD PTR [rsi+128]
	mov QWORD PTR [rdi+512], rax
	mov rax, QWORD PTR [rsi+136]
	mov QWORD PTR [rdi+544], rax
	mov rax, QWORD PTR [rsi+144]
	mov QWORD PTR [rdi+576], rax
	mov rax, QWORD PTR [rsi+152]
	mov QWORD PTR [rdi+608], rax
	mov rax, QWORD PTR [rsi+160]
	mov QWORD PTR [rdi+640], rax
	mov rax, QWORD PTR [rsi+168]
	mov QWORD PTR [rdi+672], rax
	mov rax, QWORD PTR [rsi+176]
	mov QWORD PTR [rdi+704], rax
	mov rax, QWORD PTR [rsi+184]
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rsi+192]
	mov QWORD PTR [rdi+768], rax
21:
	mov r10d, 5
22:
	cmp r10, r9
	ja 23f
	jmp 24f
23:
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
	add r11, 136
24:
	mov rax, rsi
	mov rsi, rdi
	add rsi, 800
	mov rdx, rdi
	add rdx, 1600
	call {vg_keccak_f1600x8_avx512}
	mov rsi, rax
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
	cmp r10, r9
	je 25f
	jmp 26f
25:
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+160]
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+192]
	mov QWORD PTR [rsi+48], rax
	mov rax, QWORD PTR [rdi+224]
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+256]
	mov QWORD PTR [rsi+64], rax
	mov rax, QWORD PTR [rdi+288]
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+320]
	mov QWORD PTR [rsi+80], rax
	mov rax, QWORD PTR [rdi+352]
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [rdi+384]
	mov QWORD PTR [rsi+96], rax
	mov rax, QWORD PTR [rdi+416]
	mov QWORD PTR [rsi+104], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rsi+112], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rsi+120], rax
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [rsi+128], rax
	mov rax, QWORD PTR [rdi+544]
	mov QWORD PTR [rsi+136], rax
	mov rax, QWORD PTR [rdi+576]
	mov QWORD PTR [rsi+144], rax
	mov rax, QWORD PTR [rdi+608]
	mov QWORD PTR [rsi+152], rax
	mov rax, QWORD PTR [rdi+640]
	mov QWORD PTR [rsi+160], rax
	mov rax, QWORD PTR [rdi+672]
	mov QWORD PTR [rsi+168], rax
	mov rax, QWORD PTR [rdi+704]
	mov QWORD PTR [rsi+176], rax
	mov rax, QWORD PTR [rdi+736]
	mov QWORD PTR [rsi+184], rax
	mov rax, QWORD PTR [rdi+768]
	mov QWORD PTR [rsi+192], rax
26:
	test r10, r10
	jne 22b
	vzeroupper
	ret
	.p2align 6
