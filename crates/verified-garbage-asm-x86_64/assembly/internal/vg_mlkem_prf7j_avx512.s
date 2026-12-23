// The functions of `src/internal/vg_mlkem_prf7j_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_prf7j_avx512:
	mov r11, rax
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
	vmovdqu YMMWORD PTR [rdi+160], ymm0
	vmovdqu YMMWORD PTR [rdi+960], ymm0
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	vmovdqu YMMWORD PTR [rdi+992], ymm0
	vmovdqu YMMWORD PTR [rdi+224], ymm0
	vmovdqu YMMWORD PTR [rdi+1024], ymm0
	vmovdqu YMMWORD PTR [rdi+256], ymm0
	vmovdqu YMMWORD PTR [rdi+1056], ymm0
	vmovdqu YMMWORD PTR [rdi+288], ymm0
	vmovdqu YMMWORD PTR [rdi+1088], ymm0
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vmovdqu YMMWORD PTR [rdi+1120], ymm0
	vmovdqu YMMWORD PTR [rdi+352], ymm0
	vmovdqu YMMWORD PTR [rdi+1152], ymm0
	vmovdqu YMMWORD PTR [rdi+384], ymm0
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+416], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm0
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vmovdqu YMMWORD PTR [rdi+1248], ymm0
	vmovdqu YMMWORD PTR [rdi+480], ymm0
	vmovdqu YMMWORD PTR [rdi+1280], ymm0
	vmovdqu YMMWORD PTR [rdi+544], ymm0
	vmovdqu YMMWORD PTR [rdi+1344], ymm0
	vmovdqu YMMWORD PTR [rdi+576], ymm0
	vmovdqu YMMWORD PTR [rdi+1376], ymm0
	vmovdqu YMMWORD PTR [rdi+608], ymm0
	vmovdqu YMMWORD PTR [rdi+1408], ymm0
	vmovdqu YMMWORD PTR [rdi+640], ymm0
	vmovdqu YMMWORD PTR [rdi+1440], ymm0
	vmovdqu YMMWORD PTR [rdi+672], ymm0
	vmovdqu YMMWORD PTR [rdi+1472], ymm0
	vmovdqu YMMWORD PTR [rdi+704], ymm0
	vmovdqu YMMWORD PTR [rdi+1504], ymm0
	vmovdqu YMMWORD PTR [rdi+736], ymm0
	vmovdqu YMMWORD PTR [rdi+1536], ymm0
	vmovdqu YMMWORD PTR [rdi+768], ymm0
	vmovdqu YMMWORD PTR [rdi+1568], ymm0
	mov rax, QWORD PTR [rsi]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+800], ymm0
	mov rax, QWORD PTR [rsi+8]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	vmovdqu YMMWORD PTR [rdi+832], ymm0
	mov rax, QWORD PTR [rsi+16]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+64], ymm0
	vmovdqu YMMWORD PTR [rdi+864], ymm0
	mov rax, QWORD PTR [rsi+24]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+96], ymm0
	vmovdqu YMMWORD PTR [rdi+896], ymm0
	movabs rax, -9223372036854775808
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rdi+512], ymm0
	vmovdqu YMMWORD PTR [rdi+1312], ymm0
	mov QWORD PTR [rdi+128], r9
	add r9, 1
	mov QWORD PTR [rdi+928], r9
	add r9, 1
	mov QWORD PTR [rdi+136], r9
	add r9, 1
	mov QWORD PTR [rdi+936], r9
	add r9, 1
	mov QWORD PTR [rdi+144], r9
	add r9, 1
	mov QWORD PTR [rdi+944], r9
	add r9, 1
	mov QWORD PTR [rdi+152], r9
	add r9, 1
	mov QWORD PTR [rdi+952], r9
	add r9, 1
	mov rax, QWORD PTR [r11]
	xor rax, QWORD PTR [rcx]
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [r11+8]
	xor rax, QWORD PTR [rcx+8]
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [r11+16]
	xor rax, QWORD PTR [rcx+16]
	mov QWORD PTR [rdi+888], rax
	mov rax, QWORD PTR [r11+24]
	xor rax, QWORD PTR [rcx+24]
	mov QWORD PTR [rdi+920], rax
	mov rax, QWORD PTR [r11+32]
	xor rax, QWORD PTR [rcx+32]
	mov QWORD PTR [rdi+952], rax
	mov rax, QWORD PTR [r11+40]
	xor rax, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+984], rax
	mov rax, QWORD PTR [r11+48]
	xor rax, QWORD PTR [rcx+48]
	mov QWORD PTR [rdi+1016], rax
	mov rax, QWORD PTR [r11+56]
	xor rax, QWORD PTR [rcx+56]
	mov QWORD PTR [rdi+1048], rax
	mov rax, QWORD PTR [r11+64]
	xor rax, QWORD PTR [rcx+64]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [r11+72]
	xor rax, QWORD PTR [rcx+72]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [r11+80]
	xor rax, QWORD PTR [rcx+80]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [r11+88]
	xor rax, QWORD PTR [rcx+88]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [r11+96]
	xor rax, QWORD PTR [rcx+96]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [r11+104]
	xor rax, QWORD PTR [rcx+104]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [r11+112]
	xor rax, QWORD PTR [rcx+112]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [r11+120]
	xor rax, QWORD PTR [rcx+120]
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [r11+128]
	xor rax, QWORD PTR [rcx+128]
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [r11+136]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [r11+144]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [r11+152]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [r11+160]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [r11+168]
	mov QWORD PTR [rdi+1496], rax
	mov rax, QWORD PTR [r11+176]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [r11+184]
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [r11+192]
	mov QWORD PTR [rdi+1592], rax
	mov r10, rdx
	mov rsi, rdi
	add rsi, 800
	mov rdx, rdi
	add rdx, 1600
	mov rcx, rdi
	add rcx, 2368
	call {vg_keccak_f1600x8_avx512}
20:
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
	mov rax, rdi
	add rax, 8
	mov rdi, rsi
	mov rsi, rax
	add r8, 128
	sub r10, 1
	jne 20b
	sub rcx, 1544
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rcx+32]
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rcx+64]
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rcx+96]
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rcx+128]
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rcx+160]
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rcx+192]
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rcx+224]
	mov QWORD PTR [r11+56], rax
	mov rax, QWORD PTR [rcx+256]
	mov QWORD PTR [r11+64], rax
	mov rax, QWORD PTR [rcx+288]
	mov QWORD PTR [r11+72], rax
	mov rax, QWORD PTR [rcx+320]
	mov QWORD PTR [r11+80], rax
	mov rax, QWORD PTR [rcx+352]
	mov QWORD PTR [r11+88], rax
	mov rax, QWORD PTR [rcx+384]
	mov QWORD PTR [r11+96], rax
	mov rax, QWORD PTR [rcx+416]
	mov QWORD PTR [r11+104], rax
	mov rax, QWORD PTR [rcx+448]
	mov QWORD PTR [r11+112], rax
	mov rax, QWORD PTR [rcx+480]
	mov QWORD PTR [r11+120], rax
	mov rax, QWORD PTR [rcx+512]
	mov QWORD PTR [r11+128], rax
	mov rax, QWORD PTR [rcx+544]
	mov QWORD PTR [r11+136], rax
	mov rax, QWORD PTR [rcx+576]
	mov QWORD PTR [r11+144], rax
	mov rax, QWORD PTR [rcx+608]
	mov QWORD PTR [r11+152], rax
	mov rax, QWORD PTR [rcx+640]
	mov QWORD PTR [r11+160], rax
	mov rax, QWORD PTR [rcx+672]
	mov QWORD PTR [r11+168], rax
	mov rax, QWORD PTR [rcx+704]
	mov QWORD PTR [r11+176], rax
	mov rax, QWORD PTR [rcx+736]
	mov QWORD PTR [r11+184], rax
	mov rax, QWORD PTR [rcx+768]
	mov QWORD PTR [r11+192], rax
	vzeroupper
	ret
	.p2align 6
