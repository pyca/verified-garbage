// The functions of `src/hmac_sha512_224.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_sha512_224_init_shani:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	cmp rcx, 129
	jae 20f
	sub rsp, 104
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+48], rbx
	mov QWORD PTR [r8+64], r12
	mov QWORD PTR [r8+72], r13
	mov QWORD PTR [r8+80], r14
	mov QWORD PTR [r8+88], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, r8
	mov r14, rdx
	mov r13, rcx
	mov rdi, rbx
	call {vg_sha512_224_init_core}
	mov rdi, r12
	call {vg_sha512_224_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r11, r14
	xor r14d, r14d
	mov rcx, r13
	shr rcx, 4
	test rcx, rcx
	je 22f
23:
	movdqu xmm1, XMMWORD PTR [r11+r14*1]
	pxor xmm1, xmm0
	mov r10, r14
	and r10, 112
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm1
	add r14, 16
	sub rcx, 1
	jne 23b
22:
	cmp r14, r13
	je 24f
25:
	movzx eax, BYTE PTR [r11+r14*1]
	xor eax, 54
	mov r10, r14
	and r10, 127
	mov BYTE PTR [rbx+r10*1+64], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+64]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+64], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+80]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+80], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+96]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+96], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+112]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+112], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+128]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+128], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+144]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+144], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+160]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+160], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+176]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+176], xmm2
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, r12
	mov rsi, r12
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	add rsp, 104
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 112
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 112
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
21:
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
20:
	.cfi_def_cfa rbp, 16
	.cfi_offset rbp, -16
	sub rsp, 1784
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+240], rbx
	mov QWORD PTR [r8+256], r12
	mov QWORD PTR [r8+264], r13
	mov QWORD PTR [r8+272], r14
	mov QWORD PTR [r8+280], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 129
	jae 26f
	mov rdx, rbx
	mov rcx, r14
	jmp 27f
26:
	mov rdi, r15
	add rdi, 880
	call {vg_sha512_224_init_core}
	mov rdi, r15
	add rdi, 880
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha512_update_scratch_shani}
	mov rdi, r15
	add rdi, 880
	mov rsi, r14
	mov rdx, r15
	add rdx, 1128
	mov rcx, r15
	call {vg_sha512_finalize_scratch_shani}
	mov rdx, r15
	add rdx, 1128
	mov ecx, 28
27:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha512_224_init_scratch_shani}
	mov rbx, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+256]
	mov r13, QWORD PTR [r15+264]
	mov r14, QWORD PTR [r15+272]
	mov r15, QWORD PTR [r15+280]
	add rsp, 1784
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1800
	test byte ptr [rsp], 0
	mov ecx, 1792
28:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 28b
	mov QWORD PTR [rsp], r11
	add rsp, 1800
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_hmac_sha512_224_init_avx512:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	cmp rcx, 129
	jae 20f
	sub rsp, 1432
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+1376], rbx
	mov QWORD PTR [r8+1392], r12
	mov QWORD PTR [r8+1400], r13
	mov QWORD PTR [r8+1408], r14
	mov QWORD PTR [r8+1416], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, r8
	mov r14, rdx
	mov r13, rcx
	mov rdi, rbx
	call {vg_sha512_224_init_core}
	mov rdi, r12
	call {vg_sha512_224_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r11, r14
	xor r14d, r14d
	mov rcx, r13
	shr rcx, 4
	test rcx, rcx
	je 22f
23:
	movdqu xmm1, XMMWORD PTR [r11+r14*1]
	pxor xmm1, xmm0
	mov r10, r14
	and r10, 112
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm1
	add r14, 16
	sub rcx, 1
	jne 23b
22:
	cmp r14, r13
	je 24f
25:
	movzx eax, BYTE PTR [r11+r14*1]
	xor eax, 54
	mov r10, r14
	and r10, 127
	mov BYTE PTR [rbx+r10*1+64], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+64]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+64], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+80]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+80], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+96]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+96], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+112]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+112], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+128]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+128], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+144]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+144], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+160]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+160], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+176]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+176], xmm2
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov rdx, r12
	mov rcx, r12
	add rcx, 64
	mov r8, r15
	call {vg_sha512_compress2_avx512}
	mov rbx, QWORD PTR [r15+1376]
	mov r12, QWORD PTR [r15+1392]
	mov r13, QWORD PTR [r15+1400]
	mov r14, QWORD PTR [r15+1408]
	mov r15, QWORD PTR [r15+1416]
	add rsp, 1432
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1440
	test byte ptr [rsp], 0
	mov ecx, 1408
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 26b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1440
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
21:
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
20:
	.cfi_def_cfa rbp, 16
	.cfi_offset rbp, -16
	sub rsp, 3112
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+1568], rbx
	mov QWORD PTR [r8+1584], r12
	mov QWORD PTR [r8+1592], r13
	mov QWORD PTR [r8+1600], r14
	mov QWORD PTR [r8+1608], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 129
	jae 27f
	mov rdx, rbx
	mov rcx, r14
	jmp 28f
27:
	mov rdi, r15
	add rdi, 2208
	call {vg_sha512_224_init_core}
	mov rdi, r15
	add rdi, 2208
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha512_update_scratch_avx2}
	mov rdi, r15
	add rdi, 2208
	mov rsi, r14
	mov rdx, r15
	add rdx, 2456
	mov rcx, r15
	call {vg_sha512_finalize_scratch_avx2}
	mov rdx, r15
	add rdx, 2456
	mov ecx, 28
28:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha512_224_init_scratch_avx512}
	mov rbx, QWORD PTR [r15+1568]
	mov r12, QWORD PTR [r15+1584]
	mov r13, QWORD PTR [r15+1592]
	mov r14, QWORD PTR [r15+1600]
	mov r15, QWORD PTR [r15+1608]
	add rsp, 3112
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 3128
	test byte ptr [rsp], 0
	mov ecx, 3072
29:
	vmovdqu YMMWORD PTR [rsp+rcx*1+24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-40], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-72], ymm0
	add ecx, -128
	jne 29b
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 3128
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_hmac_sha512_224_init_avx2:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	cmp rcx, 129
	jae 20f
	sub rsp, 1432
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+1376], rbx
	mov QWORD PTR [r8+1392], r12
	mov QWORD PTR [r8+1400], r13
	mov QWORD PTR [r8+1408], r14
	mov QWORD PTR [r8+1416], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, r8
	mov r14, rdx
	mov r13, rcx
	mov rdi, rbx
	call {vg_sha512_224_init_core}
	mov rdi, r12
	call {vg_sha512_224_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r11, r14
	xor r14d, r14d
	mov rcx, r13
	shr rcx, 4
	test rcx, rcx
	je 22f
23:
	movdqu xmm1, XMMWORD PTR [r11+r14*1]
	pxor xmm1, xmm0
	mov r10, r14
	and r10, 112
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm1
	add r14, 16
	sub rcx, 1
	jne 23b
22:
	cmp r14, r13
	je 24f
25:
	movzx eax, BYTE PTR [r11+r14*1]
	xor eax, 54
	mov r10, r14
	and r10, 127
	mov BYTE PTR [rbx+r10*1+64], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+64]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+64], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+80]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+80], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+96]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+96], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+112]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+112], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+128]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+128], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+144]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+144], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+160]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+160], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+176]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+176], xmm2
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, r12
	mov rsi, r12
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, QWORD PTR [r15+1376]
	mov r12, QWORD PTR [r15+1392]
	mov r13, QWORD PTR [r15+1400]
	mov r14, QWORD PTR [r15+1408]
	mov r15, QWORD PTR [r15+1416]
	add rsp, 1432
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1440
	test byte ptr [rsp], 0
	mov ecx, 1408
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 26b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1440
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
21:
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
20:
	.cfi_def_cfa rbp, 16
	.cfi_offset rbp, -16
	sub rsp, 3112
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+1568], rbx
	mov QWORD PTR [r8+1584], r12
	mov QWORD PTR [r8+1592], r13
	mov QWORD PTR [r8+1600], r14
	mov QWORD PTR [r8+1608], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 129
	jae 27f
	mov rdx, rbx
	mov rcx, r14
	jmp 28f
27:
	mov rdi, r15
	add rdi, 2208
	call {vg_sha512_224_init_core}
	mov rdi, r15
	add rdi, 2208
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha512_update_scratch_avx2}
	mov rdi, r15
	add rdi, 2208
	mov rsi, r14
	mov rdx, r15
	add rdx, 2456
	mov rcx, r15
	call {vg_sha512_finalize_scratch_avx2}
	mov rdx, r15
	add rdx, 2456
	mov ecx, 28
28:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha512_224_init_scratch_avx2}
	mov rbx, QWORD PTR [r15+1568]
	mov r12, QWORD PTR [r15+1584]
	mov r13, QWORD PTR [r15+1592]
	mov r14, QWORD PTR [r15+1600]
	mov r15, QWORD PTR [r15+1608]
	add rsp, 3112
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 3128
	test byte ptr [rsp], 0
	mov ecx, 3072
29:
	vmovdqu YMMWORD PTR [rsp+rcx*1+24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-40], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-72], ymm0
	add ecx, -128
	jne 29b
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 3128
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_hmac_sha512_224_init:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	cmp rcx, 129
	jae 20f
	sub rsp, 296
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+240], rbx
	mov QWORD PTR [r8+256], r12
	mov QWORD PTR [r8+264], r13
	mov QWORD PTR [r8+272], r14
	mov QWORD PTR [r8+280], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, r8
	mov r14, rdx
	mov r13, rcx
	mov rdi, rbx
	call {vg_sha512_224_init_core}
	mov rdi, r12
	call {vg_sha512_224_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r11, r14
	xor r14d, r14d
	mov rcx, r13
	shr rcx, 4
	test rcx, rcx
	je 22f
23:
	movdqu xmm1, XMMWORD PTR [r11+r14*1]
	pxor xmm1, xmm0
	mov r10, r14
	and r10, 112
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm1
	add r14, 16
	sub rcx, 1
	jne 23b
22:
	cmp r14, r13
	je 24f
25:
	movzx eax, BYTE PTR [r11+r14*1]
	xor eax, 54
	mov r10, r14
	and r10, 127
	mov BYTE PTR [rbx+r10*1+64], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+64]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+64], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+80]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+80], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+96]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+96], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+112]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+112], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+128]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+128], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+144]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+144], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+160]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+160], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+176]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+176], xmm2
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, r12
	mov rsi, r12
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+256]
	mov r13, QWORD PTR [r15+264]
	mov r14, QWORD PTR [r15+272]
	mov r15, QWORD PTR [r15+280]
	add rsp, 296
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 304
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+288], xmm0
	movdqu XMMWORD PTR [rsp+272], xmm0
	movdqu XMMWORD PTR [rsp+256], xmm0
	movdqu XMMWORD PTR [rsp+240], xmm0
	movdqu XMMWORD PTR [rsp+224], xmm0
	movdqu XMMWORD PTR [rsp+208], xmm0
	movdqu XMMWORD PTR [rsp+192], xmm0
	movdqu XMMWORD PTR [rsp+176], xmm0
	movdqu XMMWORD PTR [rsp+160], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 304
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
21:
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
20:
	.cfi_def_cfa rbp, 16
	.cfi_offset rbp, -16
	sub rsp, 1976
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+432], rbx
	mov QWORD PTR [r8+448], r12
	mov QWORD PTR [r8+456], r13
	mov QWORD PTR [r8+464], r14
	mov QWORD PTR [r8+472], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 129
	jae 26f
	mov rdx, rbx
	mov rcx, r14
	jmp 27f
26:
	mov rdi, r15
	add rdi, 1072
	call {vg_sha512_224_init_core}
	mov rdi, r15
	add rdi, 1072
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha512_update_scratch}
	mov rdi, r15
	add rdi, 1072
	mov rsi, r14
	mov rdx, r15
	add rdx, 1320
	mov rcx, r15
	call {vg_sha512_finalize_scratch}
	mov rdx, r15
	add rdx, 1320
	mov ecx, 28
27:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha512_224_init_scratch}
	mov rbx, QWORD PTR [r15+432]
	mov r12, QWORD PTR [r15+448]
	mov r13, QWORD PTR [r15+456]
	mov r14, QWORD PTR [r15+464]
	mov r15, QWORD PTR [r15+472]
	add rsp, 1976
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 1992
	test byte ptr [rsp], 0
	mov ecx, 1984
28:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 28b
	mov QWORD PTR [rsp], r11
	add rsp, 1992
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_hmac_sha512_224_finalize_shani:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	sub rsp, 248
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+48], rbx
	mov QWORD PTR [r8+64], r12
	mov QWORD PTR [r8+72], r13
	mov QWORD PTR [r8+80], r14
	mov QWORD PTR [r8+88], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rcx
	mov r15, r8
	mov rsi, rdx
	mov rdx, r15
	add rdx, 96
	mov rcx, r15
	call {vg_sha512_finalize_scratch_shani}
	movdqu xmm0, XMMWORD PTR [r12]
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu xmm0, XMMWORD PTR [r12+16]
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu xmm0, XMMWORD PTR [r12+32]
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu xmm0, XMMWORD PTR [r12+48]
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu xmm0, XMMWORD PTR [r15+96]
	movdqu XMMWORD PTR [rbx+64], xmm0
	mov rax, QWORD PTR [r15+112]
	mov QWORD PTR [rbx+80], rax
	mov eax, DWORD PTR [r15+120]
	mov DWORD PTR [rbx+88], eax
	mov r11, rbx
	add r11, 64
	mov eax, 128
	mov DWORD PTR [r11+28], eax
	xor eax, eax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r11+32], xmm0
	movdqu XMMWORD PTR [r11+48], xmm0
	movdqu XMMWORD PTR [r11+64], xmm0
	movdqu XMMWORD PTR [r11+80], xmm0
	movdqu XMMWORD PTR [r11+96], xmm0
	mov r12d, 156
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu XMMWORD PTR [r11+112], xmm7
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov r11, rbx
	add r11, 64
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [r11+56], rax
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu XMMWORD PTR [r13], xmm0
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [r13+16], rax
	mov eax, DWORD PTR [r11+24]
	mov DWORD PTR [r13+24], eax
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	add rsp, 248
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 256
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	add rsp, 256
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_hmac_sha512_224_finalize_avx2:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	sub rsp, 1576
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+1376], rbx
	mov QWORD PTR [r8+1392], r12
	mov QWORD PTR [r8+1400], r13
	mov QWORD PTR [r8+1408], r14
	mov QWORD PTR [r8+1416], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rcx
	mov r15, r8
	mov rsi, rdx
	mov rdx, r15
	add rdx, 1424
	mov rcx, r15
	call {vg_sha512_finalize_scratch_avx2}
	movdqu xmm0, XMMWORD PTR [r12]
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu xmm0, XMMWORD PTR [r12+16]
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu xmm0, XMMWORD PTR [r12+32]
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu xmm0, XMMWORD PTR [r12+48]
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu xmm0, XMMWORD PTR [r15+1424]
	movdqu XMMWORD PTR [rbx+64], xmm0
	mov rax, QWORD PTR [r15+1440]
	mov QWORD PTR [rbx+80], rax
	mov eax, DWORD PTR [r15+1448]
	mov DWORD PTR [rbx+88], eax
	mov r11, rbx
	add r11, 64
	mov eax, 128
	mov DWORD PTR [r11+28], eax
	xor eax, eax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r11+32], xmm0
	movdqu XMMWORD PTR [r11+48], xmm0
	movdqu XMMWORD PTR [r11+64], xmm0
	movdqu XMMWORD PTR [r11+80], xmm0
	movdqu XMMWORD PTR [r11+96], xmm0
	mov r12d, 156
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu XMMWORD PTR [r11+112], xmm7
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov r11, rbx
	add r11, 64
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [r11+56], rax
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu XMMWORD PTR [r13], xmm0
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [r13+16], rax
	mov eax, DWORD PTR [r11+24]
	mov DWORD PTR [r13+24], eax
	mov rbx, QWORD PTR [r15+1376]
	mov r12, QWORD PTR [r15+1392]
	mov r13, QWORD PTR [r15+1400]
	mov r14, QWORD PTR [r15+1408]
	mov r15, QWORD PTR [r15+1416]
	add rsp, 1576
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 1584
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+1488], ymm0
	vmovdqu YMMWORD PTR [rsp+1456], ymm0
	movdqu XMMWORD PTR [rsp+1440], xmm0
	vmovdqu YMMWORD PTR [rsp+256], ymm0
	vmovdqu YMMWORD PTR [rsp+224], ymm0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 1584
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_hmac_sha512_224_finalize:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	sub rsp, 440
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+240], rbx
	mov QWORD PTR [r8+256], r12
	mov QWORD PTR [r8+264], r13
	mov QWORD PTR [r8+272], r14
	mov QWORD PTR [r8+280], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rcx
	mov r15, r8
	mov rsi, rdx
	mov rdx, r15
	add rdx, 288
	mov rcx, r15
	call {vg_sha512_finalize_scratch}
	movdqu xmm0, XMMWORD PTR [r12]
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu xmm0, XMMWORD PTR [r12+16]
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu xmm0, XMMWORD PTR [r12+32]
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu xmm0, XMMWORD PTR [r12+48]
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu xmm0, XMMWORD PTR [r15+288]
	movdqu XMMWORD PTR [rbx+64], xmm0
	mov rax, QWORD PTR [r15+304]
	mov QWORD PTR [rbx+80], rax
	mov eax, DWORD PTR [r15+312]
	mov DWORD PTR [rbx+88], eax
	mov r11, rbx
	add r11, 64
	mov eax, 128
	mov DWORD PTR [r11+28], eax
	xor eax, eax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [r11+32], xmm0
	movdqu XMMWORD PTR [r11+48], xmm0
	movdqu XMMWORD PTR [r11+64], xmm0
	movdqu XMMWORD PTR [r11+80], xmm0
	movdqu XMMWORD PTR [r11+96], xmm0
	mov r12d, 156
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu XMMWORD PTR [r11+112], xmm7
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov r11, rbx
	add r11, 64
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [r11+56], rax
	movdqu xmm0, XMMWORD PTR [r11]
	movdqu XMMWORD PTR [r13], xmm0
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [r13+16], rax
	mov eax, DWORD PTR [r11+24]
	mov DWORD PTR [r13+24], eax
	mov rbx, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+256]
	mov r13, QWORD PTR [r15+264]
	mov r14, QWORD PTR [r15+272]
	mov r15, QWORD PTR [r15+280]
	add rsp, 440
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 448
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
	movdqu XMMWORD PTR [rsp+144], xmm0
	movdqu XMMWORD PTR [rsp+128], xmm0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	add rsp, 448
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6
