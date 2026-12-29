// The functions of `src/internal/vg_ed25519_verify_equation_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_equation_ifma:
	mov rax, rdx
	mov rdx, rcx
	mov QWORD PTR [rdx], rbx
	mov QWORD PTR [rdx+16], r12
	mov QWORD PTR [rdx+24], r13
	mov QWORD PTR [rdx+32], r14
	mov QWORD PTR [rdx+40], r15
	mov QWORD PTR [rdx+7936], rdi
	mov QWORD PTR [rdx+7944], rsi
	mov QWORD PTR [rdx+7952], rax
	mov rdi, rdx
	lea rax, {VG_ED25519_VERIFY_BASE}
	mov QWORD PTR [rdi+7960], rax
	mov rdx, QWORD PTR [rdi+7944]
	add rdx, 32
	mov r8, QWORD PTR [rdx]
	mov r9, QWORD PTR [rdx+8]
	mov r10, QWORD PTR [rdx+16]
	mov r11, QWORD PTR [rdx+24]
	mov r12, r8
	mov r13, r9
	mov r14, r10
	mov r15, r11
	movabs rcx, 6346243789798364141
	sub r8, rcx
	movabs rcx, 1503914060200516822
	sbb r9, rcx
	sbb r10, 0
	movabs rcx, 1152921504606846976
	sbb r11, rcx
	jb 20f
	xor eax, eax
	jmp 21f
20:
	call {vg_ed25519_decode_powers_adx}
	mov rdx, QWORD PTR [rdi+7936]
	call {vg_ed25519_point_decode_adx}
	test rax, rax
	jne 22f
	xor eax, eax
	jmp 23f
22:
	xor ebx, ebx
	mov rax, rbx
	mov rcx, 128
	mul rcx
	add rax, rdi
	mov rcx, 7424
	add rax, rcx
	mov r8, QWORD PTR [rdi+64]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+80]
	mov r11, QWORD PTR [rdi+88]
	mov QWORD PTR [rax], r8
	mov QWORD PTR [rax+8], r9
	mov QWORD PTR [rax+16], r10
	mov QWORD PTR [rax+24], r11
	mov r8, QWORD PTR [rdi+96]
	mov r9, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+120]
	mov QWORD PTR [rax+32], r8
	mov QWORD PTR [rax+40], r9
	mov QWORD PTR [rax+48], r10
	mov QWORD PTR [rax+56], r11
	mov r8, QWORD PTR [rdi+128]
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+144]
	mov r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rax+64], r8
	mov QWORD PTR [rax+72], r9
	mov QWORD PTR [rax+80], r10
	mov QWORD PTR [rax+88], r11
	mov r8, QWORD PTR [rdi+160]
	mov r9, QWORD PTR [rdi+168]
	mov r10, QWORD PTR [rdi+176]
	mov r11, QWORD PTR [rdi+184]
	mov QWORD PTR [rax+96], r8
	mov QWORD PTR [rax+104], r9
	mov QWORD PTR [rax+112], r10
	mov QWORD PTR [rax+120], r11
	mov rax, rdi
	mov r8, QWORD PTR [rax+7680]
	mov r9, QWORD PTR [rax+7688]
	mov r10, QWORD PTR [rax+7696]
	mov r11, QWORD PTR [rax+7704]
	mov QWORD PTR [rdi+544], r8
	mov QWORD PTR [rdi+552], r9
	mov QWORD PTR [rdi+560], r10
	mov QWORD PTR [rdi+568], r11
	mov rdx, QWORD PTR [rdi+7944]
	call {vg_ed25519_point_decode_adx}
	test rax, rax
	jne 24f
	xor eax, eax
	jmp 25f
24:
	xor ebx, ebx
	mov rax, rbx
	mov rcx, 128
	mul rcx
	add rax, rdi
	mov rcx, 7552
	add rax, rcx
	mov r8, QWORD PTR [rdi+64]
	mov r9, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+80]
	mov r11, QWORD PTR [rdi+88]
	mov QWORD PTR [rax], r8
	mov QWORD PTR [rax+8], r9
	mov QWORD PTR [rax+16], r10
	mov QWORD PTR [rax+24], r11
	mov r8, QWORD PTR [rdi+96]
	mov r9, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+112]
	mov r11, QWORD PTR [rdi+120]
	mov QWORD PTR [rax+32], r8
	mov QWORD PTR [rax+40], r9
	mov QWORD PTR [rax+48], r10
	mov QWORD PTR [rax+56], r11
	mov r8, QWORD PTR [rdi+128]
	mov r9, QWORD PTR [rdi+136]
	mov r10, QWORD PTR [rdi+144]
	mov r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rax+64], r8
	mov QWORD PTR [rax+72], r9
	mov QWORD PTR [rax+80], r10
	mov QWORD PTR [rax+88], r11
	mov r8, QWORD PTR [rdi+160]
	mov r9, QWORD PTR [rdi+168]
	mov r10, QWORD PTR [rdi+176]
	mov r11, QWORD PTR [rdi+184]
	mov QWORD PTR [rax+96], r8
	mov QWORD PTR [rax+104], r9
	mov QWORD PTR [rax+112], r10
	mov QWORD PTR [rax+120], r11
	movabs r8, 8496970652267935907
	movabs r9, 31536524315187371
	movabs r10, -8302596497594521448
	movabs r11, 5909686906226998899
	mov QWORD PTR [rdi+576], r8
	mov QWORD PTR [rdi+584], r9
	mov QWORD PTR [rdi+592], r10
	mov QWORD PTR [rdi+600], r11
	call {vg_ed25519_verify_table_adx}
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+64], r8
	mov QWORD PTR [rdi+72], r9
	mov QWORD PTR [rdi+80], r10
	mov QWORD PTR [rdi+88], r11
	mov r8, 1
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+96], r8
	mov QWORD PTR [rdi+104], r9
	mov QWORD PTR [rdi+112], r10
	mov QWORD PTR [rdi+120], r11
	mov r8, 1
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+160], r8
	mov QWORD PTR [rdi+168], r9
	mov QWORD PTR [rdi+176], r10
	mov QWORD PTR [rdi+184], r11
	mov rax, 64
	mov QWORD PTR [rdi+56], rax
26:
	mov rbx, QWORD PTR [rdi+56]
	sub rbx, 1
	mov QWORD PTR [rdi+56], rbx
	mov rsi, QWORD PTR [rdi+7952]
	add rsi, 0
	mov rax, QWORD PTR [rdi+56]
	movzx ebx, BYTE PTR [rsi+rax*1]
	test rbx, rbx
	jne 27f
	mov rbx, QWORD PTR [rdi+56]
	cmp rbx, 32
	jmp 28f
27:
	mov rax, QWORD PTR [rdi+56]
	add rax, 1
	mov QWORD PTR [rdi+56], rax
	cmp rax, rax
28:
	jne 26b
	call {vg_ed25519_verify_recode}
	movabs rax, 2251799813685247
	mov ecx, 19
	movabs rdx, 4611686018427348992
	movabs r13, 4611686018427385856
	mov r8d, 8191
	mov r9d, 67108863
	movabs r10, 549755813887
	mov r11d, 1
	mov r12d, 121665
	vmovq xmm9, rax
	vpbroadcastq ymm9, xmm9
	vmovdqu YMMWORD PTR [rdi+1664], ymm9
	vmovq xmm10, rcx
	vpbroadcastq ymm10, xmm10
	vmovdqu YMMWORD PTR [rdi+1696], ymm10
	vmovq xmm10, rdx
	vpbroadcastq ymm10, xmm10
	vmovdqu YMMWORD PTR [rdi+1728], ymm10
	vmovq xmm10, r13
	vpbroadcastq ymm10, xmm10
	vmovdqu YMMWORD PTR [rdi+1760], ymm10
	vmovq xmm10, r8
	vpbroadcastq ymm10, xmm10
	vmovdqu YMMWORD PTR [rdi+1792], ymm10
	vmovq xmm10, r9
	vpbroadcastq ymm10, xmm10
	vmovdqu YMMWORD PTR [rdi+1824], ymm10
	vmovq xmm10, r10
	vpbroadcastq ymm10, xmm10
	vmovdqu YMMWORD PTR [rdi+1856], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+64]
	vmovdqu ymm12, YMMWORD PTR [rdi+96]
	vmovdqu ymm13, YMMWORD PTR [rdi+128]
	vmovdqu ymm14, YMMWORD PTR [rdi+160]
	vpunpcklqdq ymm0, ymm11, ymm12
	vpunpckhqdq ymm1, ymm11, ymm12
	vpunpcklqdq ymm2, ymm13, ymm14
	vpunpckhqdq ymm3, ymm13, ymm14
	vperm2i128 ymm5, ymm0, ymm2, 32
	vperm2i128 ymm6, ymm1, ymm3, 32
	vperm2i128 ymm7, ymm0, ymm2, 49
	vperm2i128 ymm8, ymm1, ymm3, 49
	vpand ymm0, ymm5, ymm9
	vpsrlq ymm1, ymm5, 51
	vpsrlq ymm11, ymm9, 13
	vpand ymm11, ymm6, ymm11
	vpsllq ymm11, ymm11, 13
	vpor ymm1, ymm1, ymm11
	vpsrlq ymm2, ymm6, 38
	vpsrlq ymm11, ymm9, 26
	vpand ymm11, ymm7, ymm11
	vpsllq ymm11, ymm11, 26
	vpor ymm2, ymm2, ymm11
	vpsrlq ymm3, ymm7, 25
	vpsrlq ymm11, ymm9, 39
	vpand ymm11, ymm8, ymm11
	vpsllq ymm11, ymm11, 39
	vpor ymm3, ymm3, ymm11
	vpsrlq ymm4, ymm8, 12
29:
	mov rbx, QWORD PTR [rdi+56]
	sub rbx, 1
	mov QWORD PTR [rdi+56], rbx
	mov rax, QWORD PTR [rdi+56]
	add rax, rax
	movzx ebx, BYTE PTR [rdi+rax*1+2048]
	movzx ecx, BYTE PTR [rdi+rax*1+2049]
	or rbx, rcx
	jne 210f
	mov rbx, QWORD PTR [rdi+56]
	test rbx, rbx
	jmp 211f
210:
	cmp rax, rax
211:
	jne 29b
	mov rax, QWORD PTR [rdi+56]
	add rax, rax
	movzx ebx, BYTE PTR [rdi+rax*1+2048]
	test rbx, rbx
	jne 212f
	jmp 213f
212:
	sub rbx, 1
	mov rax, rbx
	mov rcx, 128
	mul rcx
	add rax, rdi
	mov rcx, 5376
	add rax, rcx
	vmovdqu ymm11, YMMWORD PTR [rax]
	vmovdqu ymm12, YMMWORD PTR [rax+32]
	vmovdqu ymm13, YMMWORD PTR [rax+64]
	vmovdqu ymm14, YMMWORD PTR [rax+96]
	vpunpcklqdq ymm5, ymm11, ymm12
	vpunpckhqdq ymm6, ymm11, ymm12
	vpunpcklqdq ymm7, ymm13, ymm14
	vpunpckhqdq ymm8, ymm13, ymm14
	vperm2i128 ymm11, ymm5, ymm7, 32
	vperm2i128 ymm12, ymm6, ymm8, 32
	vperm2i128 ymm13, ymm5, ymm7, 49
	vperm2i128 ymm14, ymm6, ymm8, 49
	vmovdqu ymm15, YMMWORD PTR [rdi+1664]
	vpand ymm5, ymm11, ymm15
	vpsrlq ymm6, ymm11, 51
	vpsrlq ymm10, ymm15, 13
	vpand ymm10, ymm12, ymm10
	vpsllq ymm10, ymm10, 13
	vpor ymm6, ymm6, ymm10
	vpsrlq ymm7, ymm12, 38
	vpsrlq ymm10, ymm15, 26
	vpand ymm10, ymm13, ymm10
	vpsllq ymm10, ymm10, 26
	vpor ymm7, ymm7, ymm10
	vpsrlq ymm8, ymm13, 25
	vpsrlq ymm10, ymm15, 39
	vpand ymm10, ymm14, ymm10
	vpsllq ymm10, ymm10, 39
	vpor ymm8, ymm8, ymm10
	vpsrlq ymm9, ymm14, 12
	vpxor ymm13, ymm13, ymm13
	vpermq ymm10, ymm0, 181
	vpermq ymm11, ymm0, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm0, ymm10, ymm11
	vpermq ymm10, ymm1, 181
	vpermq ymm11, ymm1, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm1, ymm10, ymm11
	vpermq ymm10, ymm2, 181
	vpermq ymm11, ymm2, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm2, ymm10, ymm11
	vpermq ymm10, ymm3, 181
	vpermq ymm11, ymm3, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm3, ymm10, ymm11
	vpermq ymm10, ymm4, 181
	vpermq ymm11, ymm4, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm4, ymm10, ymm11
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm0
	vmovdqu YMMWORD PTR [rdi+1056], ymm1
	vmovdqu YMMWORD PTR [rdi+1088], ymm2
	vmovdqu YMMWORD PTR [rdi+1120], ymm3
	vmovdqu YMMWORD PTR [rdi+1152], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
	vpermq ymm10, ymm0, 125
	vpermq ymm11, ymm0, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm0, ymm10, 36
	vpermq ymm5, ymm10, 222
	vpermq ymm10, ymm1, 125
	vpermq ymm11, ymm1, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm1, ymm10, 36
	vpermq ymm6, ymm10, 222
	vpermq ymm10, ymm2, 125
	vpermq ymm11, ymm2, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm2, ymm10, 36
	vpermq ymm7, ymm10, 222
	vpermq ymm10, ymm3, 125
	vpermq ymm11, ymm3, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm3, ymm10, 36
	vpermq ymm8, ymm10, 222
	vpermq ymm10, ymm4, 125
	vpermq ymm11, ymm4, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm4, ymm10, 36
	vpermq ymm9, ymm10, 222
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm9, 51
	vpand ymm9, ymm9, ymm10
	vpsrlq ymm12, ymm8, 51
	vpand ymm8, ymm8, ymm10
	vpaddq ymm9, ymm9, ymm12
	vpsrlq ymm12, ymm7, 51
	vpand ymm7, ymm7, ymm10
	vpaddq ymm8, ymm8, ymm12
	vpsrlq ymm12, ymm6, 51
	vpand ymm6, ymm6, ymm10
	vpaddq ymm7, ymm7, ymm12
	vpsrlq ymm12, ymm5, 51
	vpand ymm5, ymm5, ymm10
	vpaddq ymm6, ymm6, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm5, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm1
	vmovdqu YMMWORD PTR [rdi+1248], ymm2
	vmovdqu YMMWORD PTR [rdi+1280], ymm3
	vmovdqu YMMWORD PTR [rdi+1312], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
213:
	mov rax, QWORD PTR [rdi+56]
	add rax, rax
	movzx ebx, BYTE PTR [rdi+rax*1+2049]
	test rbx, rbx
	jne 214f
	jmp 215f
214:
	sub rbx, 1
	mov rax, rbx
	mov rcx, 128
	mul rcx
	mov rcx, QWORD PTR [rdi+7960]
	add rax, rcx
	vmovdqu ymm11, YMMWORD PTR [rax]
	vmovdqu ymm12, YMMWORD PTR [rax+32]
	vmovdqu ymm13, YMMWORD PTR [rax+64]
	vmovdqu ymm14, YMMWORD PTR [rax+96]
	vpunpcklqdq ymm5, ymm11, ymm12
	vpunpckhqdq ymm6, ymm11, ymm12
	vpunpcklqdq ymm7, ymm13, ymm14
	vpunpckhqdq ymm8, ymm13, ymm14
	vperm2i128 ymm11, ymm5, ymm7, 32
	vperm2i128 ymm12, ymm6, ymm8, 32
	vperm2i128 ymm13, ymm5, ymm7, 49
	vperm2i128 ymm14, ymm6, ymm8, 49
	vmovdqu ymm15, YMMWORD PTR [rdi+1664]
	vpand ymm5, ymm11, ymm15
	vpsrlq ymm6, ymm11, 51
	vpsrlq ymm10, ymm15, 13
	vpand ymm10, ymm12, ymm10
	vpsllq ymm10, ymm10, 13
	vpor ymm6, ymm6, ymm10
	vpsrlq ymm7, ymm12, 38
	vpsrlq ymm10, ymm15, 26
	vpand ymm10, ymm13, ymm10
	vpsllq ymm10, ymm10, 26
	vpor ymm7, ymm7, ymm10
	vpsrlq ymm8, ymm13, 25
	vpsrlq ymm10, ymm15, 39
	vpand ymm10, ymm14, ymm10
	vpsllq ymm10, ymm10, 39
	vpor ymm8, ymm8, ymm10
	vpsrlq ymm9, ymm14, 12
	vpxor ymm13, ymm13, ymm13
	vpermq ymm10, ymm0, 181
	vpermq ymm11, ymm0, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm0, ymm10, ymm11
	vpermq ymm10, ymm1, 181
	vpermq ymm11, ymm1, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm1, ymm10, ymm11
	vpermq ymm10, ymm2, 181
	vpermq ymm11, ymm2, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm2, ymm10, ymm11
	vpermq ymm10, ymm3, 181
	vpermq ymm11, ymm3, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm3, ymm10, ymm11
	vpermq ymm10, ymm4, 181
	vpermq ymm11, ymm4, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm4, ymm10, ymm11
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm0
	vmovdqu YMMWORD PTR [rdi+1056], ymm1
	vmovdqu YMMWORD PTR [rdi+1088], ymm2
	vmovdqu YMMWORD PTR [rdi+1120], ymm3
	vmovdqu YMMWORD PTR [rdi+1152], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
	vpermq ymm10, ymm0, 125
	vpermq ymm11, ymm0, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm0, ymm10, 36
	vpermq ymm5, ymm10, 222
	vpermq ymm10, ymm1, 125
	vpermq ymm11, ymm1, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm1, ymm10, 36
	vpermq ymm6, ymm10, 222
	vpermq ymm10, ymm2, 125
	vpermq ymm11, ymm2, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm2, ymm10, 36
	vpermq ymm7, ymm10, 222
	vpermq ymm10, ymm3, 125
	vpermq ymm11, ymm3, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm3, ymm10, 36
	vpermq ymm8, ymm10, 222
	vpermq ymm10, ymm4, 125
	vpermq ymm11, ymm4, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm4, ymm10, 36
	vpermq ymm9, ymm10, 222
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm9, 51
	vpand ymm9, ymm9, ymm10
	vpsrlq ymm12, ymm8, 51
	vpand ymm8, ymm8, ymm10
	vpaddq ymm9, ymm9, ymm12
	vpsrlq ymm12, ymm7, 51
	vpand ymm7, ymm7, ymm10
	vpaddq ymm8, ymm8, ymm12
	vpsrlq ymm12, ymm6, 51
	vpand ymm6, ymm6, ymm10
	vpaddq ymm7, ymm7, ymm12
	vpsrlq ymm12, ymm5, 51
	vpand ymm5, ymm5, ymm10
	vpaddq ymm6, ymm6, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm5, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm1
	vmovdqu YMMWORD PTR [rdi+1248], ymm2
	vmovdqu YMMWORD PTR [rdi+1280], ymm3
	vmovdqu YMMWORD PTR [rdi+1312], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
215:
	mov rbx, QWORD PTR [rdi+56]
	test rbx, rbx
	jne 216f
	jmp 217f
216:
218:
	mov rbx, QWORD PTR [rdi+56]
	sub rbx, 1
	mov QWORD PTR [rdi+56], rbx
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vpermq ymm10, ymm0, 36
	vmovdqu YMMWORD PTR [rdi+1024], ymm10
	vpermq ymm5, ymm0, 100
	vpermq ymm10, ymm1, 36
	vmovdqu YMMWORD PTR [rdi+1056], ymm10
	vpermq ymm6, ymm1, 100
	vpermq ymm10, ymm2, 36
	vmovdqu YMMWORD PTR [rdi+1088], ymm10
	vpermq ymm7, ymm2, 100
	vpermq ymm10, ymm3, 36
	vmovdqu YMMWORD PTR [rdi+1120], ymm10
	vpermq ymm8, ymm3, 100
	vpermq ymm10, ymm4, 36
	vmovdqu YMMWORD PTR [rdi+1152], ymm10
	vpermq ymm9, ymm4, 100
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
	vpermq ymm10, ymm0, 225
	vpaddq ymm11, ymm0, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpaddq ymm12, ymm12, ymm0
	vpsubq ymm12, ymm12, ymm10
	vpermq ymm13, ymm12, 0
	vpermq ymm10, ymm11, 170
	vpaddq ymm10, ymm10, ymm13
	vpermq ymm13, ymm11, 255
	vpblendd ymm13, ymm13, ymm12, 12
	vpblendd ymm0, ymm13, ymm10, 48
	vpermq ymm13, ymm12, 85
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vpblendd ymm5, ymm10, ymm13, 48
	vpermq ymm10, ymm1, 225
	vpaddq ymm11, ymm1, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpaddq ymm12, ymm12, ymm1
	vpsubq ymm12, ymm12, ymm10
	vpermq ymm13, ymm12, 0
	vpermq ymm10, ymm11, 170
	vpaddq ymm10, ymm10, ymm13
	vpermq ymm13, ymm11, 255
	vpblendd ymm13, ymm13, ymm12, 12
	vpblendd ymm1, ymm13, ymm10, 48
	vpermq ymm13, ymm12, 85
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vpblendd ymm6, ymm10, ymm13, 48
	vpermq ymm10, ymm2, 225
	vpaddq ymm11, ymm2, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpaddq ymm12, ymm12, ymm2
	vpsubq ymm12, ymm12, ymm10
	vpermq ymm13, ymm12, 0
	vpermq ymm10, ymm11, 170
	vpaddq ymm10, ymm10, ymm13
	vpermq ymm13, ymm11, 255
	vpblendd ymm13, ymm13, ymm12, 12
	vpblendd ymm2, ymm13, ymm10, 48
	vpermq ymm13, ymm12, 85
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vpblendd ymm7, ymm10, ymm13, 48
	vpermq ymm10, ymm3, 225
	vpaddq ymm11, ymm3, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpaddq ymm12, ymm12, ymm3
	vpsubq ymm12, ymm12, ymm10
	vpermq ymm13, ymm12, 0
	vpermq ymm10, ymm11, 170
	vpaddq ymm10, ymm10, ymm13
	vpermq ymm13, ymm11, 255
	vpblendd ymm13, ymm13, ymm12, 12
	vpblendd ymm3, ymm13, ymm10, 48
	vpermq ymm13, ymm12, 85
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vpblendd ymm8, ymm10, ymm13, 48
	vpermq ymm10, ymm4, 225
	vpaddq ymm11, ymm4, ymm10
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpaddq ymm12, ymm12, ymm4
	vpsubq ymm12, ymm12, ymm10
	vpermq ymm13, ymm12, 0
	vpermq ymm10, ymm11, 170
	vpaddq ymm10, ymm10, ymm13
	vpermq ymm13, ymm11, 255
	vpblendd ymm13, ymm13, ymm12, 12
	vpblendd ymm4, ymm13, ymm10, 48
	vpermq ymm13, ymm12, 85
	vpermq ymm11, ymm11, 0
	vpblendd ymm10, ymm10, ymm11, 204
	vpblendd ymm9, ymm10, ymm13, 48
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm9, 51
	vpand ymm9, ymm9, ymm10
	vpsrlq ymm12, ymm8, 51
	vpand ymm8, ymm8, ymm10
	vpaddq ymm9, ymm9, ymm12
	vpsrlq ymm12, ymm7, 51
	vpand ymm7, ymm7, ymm10
	vpaddq ymm8, ymm8, ymm12
	vpsrlq ymm12, ymm6, 51
	vpand ymm6, ymm6, ymm10
	vpaddq ymm7, ymm7, ymm12
	vpsrlq ymm12, ymm5, 51
	vpand ymm5, ymm5, ymm10
	vpaddq ymm6, ymm6, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm5, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm1
	vmovdqu YMMWORD PTR [rdi+1248], ymm2
	vmovdqu YMMWORD PTR [rdi+1280], ymm3
	vmovdqu YMMWORD PTR [rdi+1312], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
	mov rax, QWORD PTR [rdi+56]
	add rax, rax
	movzx ebx, BYTE PTR [rdi+rax*1+2048]
	test rbx, rbx
	jne 219f
	jmp 220f
219:
	sub rbx, 1
	mov rax, rbx
	mov rcx, 128
	mul rcx
	add rax, rdi
	mov rcx, 5376
	add rax, rcx
	vmovdqu ymm11, YMMWORD PTR [rax]
	vmovdqu ymm12, YMMWORD PTR [rax+32]
	vmovdqu ymm13, YMMWORD PTR [rax+64]
	vmovdqu ymm14, YMMWORD PTR [rax+96]
	vpunpcklqdq ymm5, ymm11, ymm12
	vpunpckhqdq ymm6, ymm11, ymm12
	vpunpcklqdq ymm7, ymm13, ymm14
	vpunpckhqdq ymm8, ymm13, ymm14
	vperm2i128 ymm11, ymm5, ymm7, 32
	vperm2i128 ymm12, ymm6, ymm8, 32
	vperm2i128 ymm13, ymm5, ymm7, 49
	vperm2i128 ymm14, ymm6, ymm8, 49
	vmovdqu ymm15, YMMWORD PTR [rdi+1664]
	vpand ymm5, ymm11, ymm15
	vpsrlq ymm6, ymm11, 51
	vpsrlq ymm10, ymm15, 13
	vpand ymm10, ymm12, ymm10
	vpsllq ymm10, ymm10, 13
	vpor ymm6, ymm6, ymm10
	vpsrlq ymm7, ymm12, 38
	vpsrlq ymm10, ymm15, 26
	vpand ymm10, ymm13, ymm10
	vpsllq ymm10, ymm10, 26
	vpor ymm7, ymm7, ymm10
	vpsrlq ymm8, ymm13, 25
	vpsrlq ymm10, ymm15, 39
	vpand ymm10, ymm14, ymm10
	vpsllq ymm10, ymm10, 39
	vpor ymm8, ymm8, ymm10
	vpsrlq ymm9, ymm14, 12
	vpxor ymm13, ymm13, ymm13
	vpermq ymm10, ymm0, 181
	vpermq ymm11, ymm0, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm0, ymm10, ymm11
	vpermq ymm10, ymm1, 181
	vpermq ymm11, ymm1, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm1, ymm10, ymm11
	vpermq ymm10, ymm2, 181
	vpermq ymm11, ymm2, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm2, ymm10, ymm11
	vpermq ymm10, ymm3, 181
	vpermq ymm11, ymm3, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm3, ymm10, ymm11
	vpermq ymm10, ymm4, 181
	vpermq ymm11, ymm4, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm4, ymm10, ymm11
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm0
	vmovdqu YMMWORD PTR [rdi+1056], ymm1
	vmovdqu YMMWORD PTR [rdi+1088], ymm2
	vmovdqu YMMWORD PTR [rdi+1120], ymm3
	vmovdqu YMMWORD PTR [rdi+1152], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
	vpermq ymm10, ymm0, 125
	vpermq ymm11, ymm0, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm0, ymm10, 36
	vpermq ymm5, ymm10, 222
	vpermq ymm10, ymm1, 125
	vpermq ymm11, ymm1, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm1, ymm10, 36
	vpermq ymm6, ymm10, 222
	vpermq ymm10, ymm2, 125
	vpermq ymm11, ymm2, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm2, ymm10, 36
	vpermq ymm7, ymm10, 222
	vpermq ymm10, ymm3, 125
	vpermq ymm11, ymm3, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm3, ymm10, 36
	vpermq ymm8, ymm10, 222
	vpermq ymm10, ymm4, 125
	vpermq ymm11, ymm4, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm4, ymm10, 36
	vpermq ymm9, ymm10, 222
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm9, 51
	vpand ymm9, ymm9, ymm10
	vpsrlq ymm12, ymm8, 51
	vpand ymm8, ymm8, ymm10
	vpaddq ymm9, ymm9, ymm12
	vpsrlq ymm12, ymm7, 51
	vpand ymm7, ymm7, ymm10
	vpaddq ymm8, ymm8, ymm12
	vpsrlq ymm12, ymm6, 51
	vpand ymm6, ymm6, ymm10
	vpaddq ymm7, ymm7, ymm12
	vpsrlq ymm12, ymm5, 51
	vpand ymm5, ymm5, ymm10
	vpaddq ymm6, ymm6, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm5, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm1
	vmovdqu YMMWORD PTR [rdi+1248], ymm2
	vmovdqu YMMWORD PTR [rdi+1280], ymm3
	vmovdqu YMMWORD PTR [rdi+1312], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
220:
	mov rax, QWORD PTR [rdi+56]
	add rax, rax
	movzx ebx, BYTE PTR [rdi+rax*1+2049]
	test rbx, rbx
	jne 221f
	jmp 222f
221:
	sub rbx, 1
	mov rax, rbx
	mov rcx, 128
	mul rcx
	mov rcx, QWORD PTR [rdi+7960]
	add rax, rcx
	vmovdqu ymm11, YMMWORD PTR [rax]
	vmovdqu ymm12, YMMWORD PTR [rax+32]
	vmovdqu ymm13, YMMWORD PTR [rax+64]
	vmovdqu ymm14, YMMWORD PTR [rax+96]
	vpunpcklqdq ymm5, ymm11, ymm12
	vpunpckhqdq ymm6, ymm11, ymm12
	vpunpcklqdq ymm7, ymm13, ymm14
	vpunpckhqdq ymm8, ymm13, ymm14
	vperm2i128 ymm11, ymm5, ymm7, 32
	vperm2i128 ymm12, ymm6, ymm8, 32
	vperm2i128 ymm13, ymm5, ymm7, 49
	vperm2i128 ymm14, ymm6, ymm8, 49
	vmovdqu ymm15, YMMWORD PTR [rdi+1664]
	vpand ymm5, ymm11, ymm15
	vpsrlq ymm6, ymm11, 51
	vpsrlq ymm10, ymm15, 13
	vpand ymm10, ymm12, ymm10
	vpsllq ymm10, ymm10, 13
	vpor ymm6, ymm6, ymm10
	vpsrlq ymm7, ymm12, 38
	vpsrlq ymm10, ymm15, 26
	vpand ymm10, ymm13, ymm10
	vpsllq ymm10, ymm10, 26
	vpor ymm7, ymm7, ymm10
	vpsrlq ymm8, ymm13, 25
	vpsrlq ymm10, ymm15, 39
	vpand ymm10, ymm14, ymm10
	vpsllq ymm10, ymm10, 39
	vpor ymm8, ymm8, ymm10
	vpsrlq ymm9, ymm14, 12
	vpxor ymm13, ymm13, ymm13
	vpermq ymm10, ymm0, 181
	vpermq ymm11, ymm0, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm0, ymm10, ymm11
	vpermq ymm10, ymm1, 181
	vpermq ymm11, ymm1, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm1, ymm10, ymm11
	vpermq ymm10, ymm2, 181
	vpermq ymm11, ymm2, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm2, ymm10, ymm11
	vpermq ymm10, ymm3, 181
	vpermq ymm11, ymm3, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm3, ymm10, ymm11
	vpermq ymm10, ymm4, 181
	vpermq ymm11, ymm4, 0
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 3
	vpblendd ymm11, ymm11, ymm13, 240
	vpaddq ymm4, ymm10, ymm11
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1024], ymm0
	vmovdqu YMMWORD PTR [rdi+1056], ymm1
	vmovdqu YMMWORD PTR [rdi+1088], ymm2
	vmovdqu YMMWORD PTR [rdi+1120], ymm3
	vmovdqu YMMWORD PTR [rdi+1152], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1024]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1056]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1088]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1120]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1152]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
	vpermq ymm10, ymm0, 125
	vpermq ymm11, ymm0, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1728]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm0, ymm10, 36
	vpermq ymm5, ymm10, 222
	vpermq ymm10, ymm1, 125
	vpermq ymm11, ymm1, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm1, ymm10, 36
	vpermq ymm6, ymm10, 222
	vpermq ymm10, ymm2, 125
	vpermq ymm11, ymm2, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm2, ymm10, 36
	vpermq ymm7, ymm10, 222
	vpermq ymm10, ymm3, 125
	vpermq ymm11, ymm3, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm3, ymm10, 36
	vpermq ymm8, ymm10, 222
	vpermq ymm10, ymm4, 125
	vpermq ymm11, ymm4, 40
	vmovdqu ymm12, YMMWORD PTR [rdi+1760]
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm11, ymm11, ymm12, 51
	vpaddq ymm10, ymm10, ymm11
	vpermq ymm4, ymm10, 36
	vpermq ymm9, ymm10, 222
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm9, 51
	vpand ymm9, ymm9, ymm10
	vpsrlq ymm12, ymm8, 51
	vpand ymm8, ymm8, ymm10
	vpaddq ymm9, ymm9, ymm12
	vpsrlq ymm12, ymm7, 51
	vpand ymm7, ymm7, ymm10
	vpaddq ymm8, ymm8, ymm12
	vpsrlq ymm12, ymm6, 51
	vpand ymm6, ymm6, ymm10
	vpaddq ymm7, ymm7, ymm12
	vpsrlq ymm12, ymm5, 51
	vpand ymm5, ymm5, ymm10
	vpaddq ymm6, ymm6, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm5, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+1184], ymm0
	vmovdqu YMMWORD PTR [rdi+1216], ymm1
	vmovdqu YMMWORD PTR [rdi+1248], ymm2
	vmovdqu YMMWORD PTR [rdi+1280], ymm3
	vmovdqu YMMWORD PTR [rdi+1312], ymm4
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm6
	vpmadd52huq ymm14, ymm10, ymm5
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm0, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm7
	vpmadd52huq ymm14, ymm10, ymm6
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm1, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm8
	vpmadd52huq ymm14, ymm10, ymm7
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm2, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm13, ymm10, ymm9
	vpmadd52huq ymm14, ymm10, ymm8
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm3, ymm11, ymm12
	vpxor ymm11, ymm11, ymm11
	vpxor ymm12, ymm12, ymm12
	vpxor ymm13, ymm13, ymm13
	vpxor ymm14, ymm14, ymm14
	vmovdqu ymm10, YMMWORD PTR [rdi+1184]
	vpmadd52luq ymm11, ymm10, ymm9
	vpmadd52huq ymm12, ymm10, ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+1216]
	vpmadd52luq ymm11, ymm10, ymm8
	vpmadd52huq ymm12, ymm10, ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+1248]
	vpmadd52luq ymm11, ymm10, ymm7
	vpmadd52huq ymm12, ymm10, ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+1280]
	vpmadd52luq ymm11, ymm10, ymm6
	vpmadd52huq ymm12, ymm10, ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+1312]
	vpmadd52luq ymm11, ymm10, ymm5
	vpmadd52huq ymm14, ymm10, ymm9
	vpsllq ymm12, ymm12, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm14, ymm14, 1
	vpaddq ymm13, ymm13, ymm14
	vpaddq ymm11, ymm11, ymm13
	vpsllq ymm12, ymm13, 1
	vpaddq ymm11, ymm11, ymm12
	vpsllq ymm12, ymm13, 4
	vpaddq ymm4, ymm11, ymm12
222:
	mov rbx, QWORD PTR [rdi+56]
	test rbx, rbx
	jne 218b
217:
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm4, 51
	vpand ymm4, ymm4, ymm10
	vpsrlq ymm12, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm12
	vpsrlq ymm12, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm12
	vpsrlq ymm12, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm12
	vpsrlq ymm12, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm12
	vmovdqu ymm12, YMMWORD PTR [rdi+1696]
	vpmadd52luq ymm0, ymm11, ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+1664]
	vpsrlq ymm11, ymm0, 51
	vpand ymm0, ymm0, ymm10
	vpaddq ymm1, ymm1, ymm11
	vpsrlq ymm11, ymm1, 51
	vpand ymm1, ymm1, ymm10
	vpaddq ymm2, ymm2, ymm11
	vpsrlq ymm11, ymm2, 51
	vpand ymm2, ymm2, ymm10
	vpaddq ymm3, ymm3, ymm11
	vpsrlq ymm11, ymm3, 51
	vpand ymm3, ymm3, ymm10
	vpaddq ymm4, ymm4, ymm11
	vmovdqu ymm11, YMMWORD PTR [rdi+1792]
	vpand ymm12, ymm1, ymm11
	vpsllq ymm12, ymm12, 51
	vpor ymm5, ymm0, ymm12
	vpsrlq ymm6, ymm1, 13
	vmovdqu ymm11, YMMWORD PTR [rdi+1824]
	vpand ymm12, ymm2, ymm11
	vpsllq ymm12, ymm12, 38
	vpor ymm6, ymm6, ymm12
	vpsrlq ymm7, ymm2, 26
	vmovdqu ymm11, YMMWORD PTR [rdi+1856]
	vpand ymm12, ymm3, ymm11
	vpsllq ymm12, ymm12, 25
	vpor ymm7, ymm7, ymm12
	vpsrlq ymm8, ymm3, 39
	vpsllq ymm12, ymm4, 12
	vpor ymm8, ymm8, ymm12
	vpunpcklqdq ymm0, ymm5, ymm6
	vpunpckhqdq ymm1, ymm5, ymm6
	vpunpcklqdq ymm2, ymm7, ymm8
	vpunpckhqdq ymm3, ymm7, ymm8
	vperm2i128 ymm5, ymm0, ymm2, 32
	vperm2i128 ymm6, ymm1, ymm3, 32
	vperm2i128 ymm7, ymm0, ymm2, 49
	vperm2i128 ymm8, ymm1, ymm3, 49
	vmovdqu YMMWORD PTR [rdi+64], ymm5
	vmovdqu YMMWORD PTR [rdi+96], ymm6
	vmovdqu YMMWORD PTR [rdi+128], ymm7
	vmovdqu YMMWORD PTR [rdi+160], ymm8
	vzeroupper
	mov rax, 7552
	add rax, rdi
	mov r8, QWORD PTR [rax]
	mov r9, QWORD PTR [rax+8]
	mov r10, QWORD PTR [rax+16]
	mov r11, QWORD PTR [rax+24]
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov r8, QWORD PTR [rax+32]
	mov r9, QWORD PTR [rax+40]
	mov r10, QWORD PTR [rax+48]
	mov r11, QWORD PTR [rax+56]
	mov QWORD PTR [rdi+224], r8
	mov QWORD PTR [rdi+232], r9
	mov QWORD PTR [rdi+240], r10
	mov QWORD PTR [rdi+248], r11
	mov r8, QWORD PTR [rax+64]
	mov r9, QWORD PTR [rax+72]
	mov r10, QWORD PTR [rax+80]
	mov r11, QWORD PTR [rax+88]
	mov QWORD PTR [rdi+256], r8
	mov QWORD PTR [rdi+264], r9
	mov QWORD PTR [rdi+272], r10
	mov QWORD PTR [rdi+280], r11
	mov r8, QWORD PTR [rax+96]
	mov r9, QWORD PTR [rax+104]
	mov r10, QWORD PTR [rax+112]
	mov r11, QWORD PTR [rax+120]
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov QWORD PTR [rdi+320], r8
	mov QWORD PTR [rdi+328], r9
	mov QWORD PTR [rdi+336], r10
	mov QWORD PTR [rdi+344], r11
	mov r8, QWORD PTR [rdi+320]
	sub r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+328]
	sbb r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+336]
	sbb r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+344]
	sbb r11, QWORD PTR [rdi+216]
	sbb rax, rax
	and rax, 38
	sub r8, rax
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb rax, rax
	and rax, 38
	sub r8, rax
	mov QWORD PTR [rdi+192], r8
	mov QWORD PTR [rdi+200], r9
	mov QWORD PTR [rdi+208], r10
	mov QWORD PTR [rdi+216], r11
	mov r8, QWORD PTR [rdi+320]
	sub r8, QWORD PTR [rdi+288]
	mov r9, QWORD PTR [rdi+328]
	sbb r9, QWORD PTR [rdi+296]
	mov r10, QWORD PTR [rdi+336]
	sbb r10, QWORD PTR [rdi+304]
	mov r11, QWORD PTR [rdi+344]
	sbb r11, QWORD PTR [rdi+312]
	sbb rax, rax
	and rax, 38
	sub r8, rax
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb rax, rax
	and rax, 38
	sub r8, rax
	mov QWORD PTR [rdi+288], r8
	mov QWORD PTR [rdi+296], r9
	mov QWORD PTR [rdi+304], r10
	mov QWORD PTR [rdi+312], r11
	call {vg_ed25519_point_equal_adx}
25:
23:
21:
	mov rdx, rdi
	mov rbx, QWORD PTR [rdx]
	mov r12, QWORD PTR [rdx+16]
	mov r13, QWORD PTR [rdx+24]
	mov r14, QWORD PTR [rdx+32]
	mov r15, QWORD PTR [rdx+40]
	ret
	.p2align 6
