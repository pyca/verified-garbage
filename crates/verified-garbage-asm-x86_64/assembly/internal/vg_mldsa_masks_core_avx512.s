// The functions of `src/internal/vg_mldsa_masks_core_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_core_avx512:
	mov r10, rdi
	mov r11, rsi
	mov rsi, r9
	mov r9, rcx
	mov rdi, r8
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
	mov rdx, rdi
	mov eax, 25
20:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 20b
	mov rdx, rcx
	mov eax, 50
21:
	vmovdqu YMMWORD PTR [rdx], ymm0
	add rdx, 32
	sub rax, 1
	jne 21b
	mov edx, 0
	movabs rax, -9223372036854775808
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+512], ymm1
	vmovdqu YMMWORD PTR [rcx+1024], ymm1
	vmovdqu YMMWORD PTR [rcx+1056], ymm1
	mov QWORD PTR [rdi+512], rdx
	mov rax, QWORD PTR [r10]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi], ymm1
	vmovdqu YMMWORD PTR [rcx], ymm1
	vmovdqu YMMWORD PTR [rcx+32], ymm1
	mov QWORD PTR [rdi], rdx
	mov rax, QWORD PTR [r10+8]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vmovdqu YMMWORD PTR [rcx+64], ymm1
	vmovdqu YMMWORD PTR [rcx+96], ymm1
	mov QWORD PTR [rdi+32], rdx
	mov rax, QWORD PTR [r10+16]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+64], ymm1
	vmovdqu YMMWORD PTR [rcx+128], ymm1
	vmovdqu YMMWORD PTR [rcx+160], ymm1
	mov QWORD PTR [rdi+64], rdx
	mov rax, QWORD PTR [r10+24]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+96], ymm1
	vmovdqu YMMWORD PTR [rcx+192], ymm1
	vmovdqu YMMWORD PTR [rcx+224], ymm1
	mov QWORD PTR [rdi+96], rdx
	mov rax, QWORD PTR [r10+32]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+128], ymm1
	vmovdqu YMMWORD PTR [rcx+256], ymm1
	vmovdqu YMMWORD PTR [rcx+288], ymm1
	mov QWORD PTR [rdi+128], rdx
	mov rax, QWORD PTR [r10+40]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vmovdqu YMMWORD PTR [rcx+320], ymm1
	vmovdqu YMMWORD PTR [rcx+352], ymm1
	mov QWORD PTR [rdi+160], rdx
	mov rax, QWORD PTR [r10+48]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+192], ymm1
	vmovdqu YMMWORD PTR [rcx+384], ymm1
	vmovdqu YMMWORD PTR [rcx+416], ymm1
	mov QWORD PTR [rdi+192], rdx
	mov rax, QWORD PTR [r10+56]
	vmovq xmm1, rax
	vpbroadcastq ymm1, xmm1
	vmovdqu YMMWORD PTR [rdi+224], ymm1
	vmovdqu YMMWORD PTR [rcx+448], ymm1
	vmovdqu YMMWORD PTR [rcx+480], ymm1
	mov QWORD PTR [rdi+224], rdx
	mov rax, QWORD PTR [r10+64]
	add rax, 2031616
	mov QWORD PTR [rdi+280], rax
	add rax, 1
	mov QWORD PTR [rdi+272], rax
	add rax, 1
	mov QWORD PTR [rdi+264], rax
	add rax, 1
	mov QWORD PTR [rcx+512], rax
	add rax, 1
	mov QWORD PTR [rcx+528], rax
	add rax, 1
	mov QWORD PTR [rcx+544], rax
	add rax, 1
	mov QWORD PTR [rcx+560], rax
	add rax, 1
	mov r10, rsi
	mov rsi, rdi
	add rsi, 800
22:
	mov rax, r10
	and rax, 7
	cmp rax, 1
	jne 23f
	jmp 24f
23:
	mov rdx, rdi
	mov eax, 17
25:
	vmovq xmm1, QWORD PTR [r11]
	vpxor ymm1, ymm1, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdx], ymm1
	add r11, 8
	add rdx, 32
	sub rax, 1
	jne 25b
24:
	test r10d, 1
	jne 26f
	jmp 27f
26:
	mov rax, r10
	and rax, 6
	add rax, rax
	add rax, rax
	add rax, rdi
	mov rdx, r10
	and rdx, 24
	add rdx, rdx
	add rcx, rdx
	mov esi, 25
28:
	vmovq xmm1, QWORD PTR [rax]
	mov rdx, QWORD PTR [rcx]
	mov QWORD PTR [rax], rdx
	vmovdqu XMMWORD PTR [rcx], xmm1
	add rax, 32
	add rcx, 64
	sub rsi, 1
	jne 28b
	mov rsi, rdi
	add rsi, 800
	mov rcx, rdi
	add rcx, 2368
27:
	mov rdx, rdi
	add rdx, 1600
	call {vg_keccak_f1600x4_avx512vl}
	mov rdx, rdi
	mov eax, 4
29:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vpunpcklqdq ymm2, ymm0, YMMWORD PTR [rdx+32]
	vpunpckhqdq ymm0, ymm0, YMMWORD PTR [rdx+32]
	vpunpcklqdq ymm3, ymm1, YMMWORD PTR [rdx+96]
	vpunpckhqdq ymm1, ymm1, YMMWORD PTR [rdx+96]
	vperm2i128 ymm4, ymm2, ymm3, 32
	vperm2i128 ymm2, ymm2, ymm3, 49
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vmovdqu YMMWORD PTR [r8], ymm4
	vmovdqu YMMWORD PTR [r8+2992], ymm2
	vmovdqu YMMWORD PTR [r8+1496], ymm3
	vmovdqu YMMWORD PTR [r8+4488], ymm0
	add r8, 32
	add rdx, 128
	sub rax, 1
	jne 29b
	mov rax, QWORD PTR [rdi+512]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+520]
	mov QWORD PTR [r8+1496], rax
	mov rax, QWORD PTR [rdi+528]
	mov QWORD PTR [r8+2992], rax
	mov rax, QWORD PTR [rdi+536]
	mov QWORD PTR [r8+4488], rax
	add r8, 8
	shr r10, 5
	cmp r10, 1
	jne 22b
	ret
	.p2align 6
