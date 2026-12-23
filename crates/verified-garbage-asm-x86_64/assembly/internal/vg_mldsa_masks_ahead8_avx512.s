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
	call {vg_keccak_f1600x8_avx512}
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
