// The functions of `src/pbkdf2_sha512_256.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha512_256_shani:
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
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 1800
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+1824]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r10, r8
	mov r8, QWORD PTR [rsp+16]
	mov QWORD PTR [r8+240], rbx
	mov QWORD PTR [r8+256], r12
	mov QWORD PTR [r8+264], r13
	mov QWORD PTR [r8+272], r14
	mov QWORD PTR [r8+280], r15
	mov r15, r8
	mov QWORD PTR [r15+248], rcx
	mov QWORD PTR [r15+288], r9
	mov eax, r10d
	sub rax, 1
	mov QWORD PTR [r15+296], rax
	mov rbx, rdi
	mov r14, rsi
	mov r12, rdx
	mov r13, rcx
	cmp r14, 129
	jae 20f
	mov rdx, rbx
	mov rcx, r14
	jmp 21f
20:
	mov rdi, r15
	add rdi, 880
	call {vg_sha512_256_init_core}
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
	add rdx, 1136
	mov rcx, r15
	call {vg_sha512_finalize_scratch_shani}
	mov rdx, r15
	add rdx, 1136
	mov ecx, 32
21:
	mov rdi, r15
	add rdi, 304
	mov rsi, r15
	add rsi, 496
	mov r8, r15
	call {vg_hmac_sha512_256_init_scratch_shani}
	xor r14d, r14d
22:
	movzx eax, BYTE PTR [r15+r14*1+304]
	mov BYTE PTR [r15+r14*1+688], al
	add r14, 1
	cmp r14, 192
	jne 22b
	mov rdi, r15
	add rdi, 688
	mov esi, 128
	mov rdx, r12
	mov rcx, r13
	mov r8, r15
	call {vg_sha512_update_scratch_shani}
	mov r13, QWORD PTR [r15+288]
	mov r12, QWORD PTR [rsp+8]
	mov ebx, 1
	test r12, r12
	je 23f
24:
	xor r14d, r14d
25:
	movzx eax, BYTE PTR [r15+r14*1+688]
	mov BYTE PTR [r15+r14*1+880], al
	add r14, 1
	cmp r14, 192
	jne 25b
	mov eax, ebx
	bswap eax
	mov DWORD PTR [r15+1200], eax
	mov rdi, r15
	add rdi, 880
	mov rsi, QWORD PTR [r15+248]
	add rsi, 128
	mov rdx, r15
	add rdx, 1200
	mov ecx, 4
	mov r8, r15
	call {vg_sha512_update_scratch_shani}
	mov rdi, r15
	add rdi, 880
	mov rsi, r15
	add rsi, 496
	mov rdx, QWORD PTR [r15+248]
	add rdx, 132
	mov rcx, r15
	add rcx, 1072
	mov r8, r15
	call {vg_hmac_sha512_256_finalize_scratch_shani}
	xor r14d, r14d
26:
	movzx eax, BYTE PTR [r15+r14*1+1072]
	mov BYTE PTR [r15+r14*1+1104], al
	add r14, 1
	cmp r14, 32
	jne 26b
	mov rdi, r15
	add rdi, 304
	mov rsi, r15
	add rsi, 1072
	mov rdx, QWORD PTR [r15+296]
	mov rcx, r15
	add rcx, 1104
	mov r8, r15
	call {vg_pbkdf2_hmac_sha512_256_iterate_shani}
	mov ecx, 32
	cmp r12, rcx
	jb 27f
	jmp 28f
27:
	mov rcx, r12
28:
	xor r14d, r14d
29:
	movzx eax, BYTE PTR [r15+r14*1+1104]
	mov BYTE PTR [r13+r14*1], al
	add r14, 1
	cmp r14, rcx
	jne 29b
	add r13, rcx
	add rbx, 1
	sub r12, rcx
	jne 24b
23:
	mov rbx, QWORD PTR [r15+240]
	mov r12, QWORD PTR [r15+256]
	mov r13, QWORD PTR [r15+264]
	mov r14, QWORD PTR [r15+272]
	mov r15, QWORD PTR [r15+280]
	add rsp, 1800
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
	sub rsp, 1816
	test byte ptr [rsp], 0
	mov ecx, 1792
210:
	vmovdqu YMMWORD PTR [rsp+rcx*1-8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-40], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-72], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-104], ymm0
	add ecx, -128
	jne 210b
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 1816
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_pbkdf2_hmac_sha512_256_avx2:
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
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 3128
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+3152]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r10, r8
	mov r8, QWORD PTR [rsp+16]
	mov QWORD PTR [r8+1568], rbx
	mov QWORD PTR [r8+1584], r12
	mov QWORD PTR [r8+1592], r13
	mov QWORD PTR [r8+1600], r14
	mov QWORD PTR [r8+1608], r15
	mov r15, r8
	mov QWORD PTR [r15+1576], rcx
	mov QWORD PTR [r15+1616], r9
	mov eax, r10d
	sub rax, 1
	mov QWORD PTR [r15+1624], rax
	mov rbx, rdi
	mov r14, rsi
	mov r12, rdx
	mov r13, rcx
	cmp r14, 129
	jae 20f
	mov rdx, rbx
	mov rcx, r14
	jmp 21f
20:
	mov rdi, r15
	add rdi, 2208
	call {vg_sha512_256_init_core}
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
	add rdx, 2464
	mov rcx, r15
	call {vg_sha512_finalize_scratch_avx2}
	mov rdx, r15
	add rdx, 2464
	mov ecx, 32
21:
	mov rdi, r15
	add rdi, 1632
	mov rsi, r15
	add rsi, 1824
	mov r8, r15
	call {vg_hmac_sha512_256_init_scratch_avx2}
	xor r14d, r14d
22:
	movzx eax, BYTE PTR [r15+r14*1+1632]
	mov BYTE PTR [r15+r14*1+2016], al
	add r14, 1
	cmp r14, 192
	jne 22b
	mov rdi, r15
	add rdi, 2016
	mov esi, 128
	mov rdx, r12
	mov rcx, r13
	mov r8, r15
	call {vg_sha512_update_scratch_avx2}
	mov r13, QWORD PTR [r15+1616]
	mov r12, QWORD PTR [rsp+8]
	mov ebx, 1
	test r12, r12
	je 23f
24:
	xor r14d, r14d
25:
	movzx eax, BYTE PTR [r15+r14*1+2016]
	mov BYTE PTR [r15+r14*1+2208], al
	add r14, 1
	cmp r14, 192
	jne 25b
	mov eax, ebx
	bswap eax
	mov DWORD PTR [r15+2528], eax
	mov rdi, r15
	add rdi, 2208
	mov rsi, QWORD PTR [r15+1576]
	add rsi, 128
	mov rdx, r15
	add rdx, 2528
	mov ecx, 4
	mov r8, r15
	call {vg_sha512_update_scratch_avx2}
	mov rdi, r15
	add rdi, 2208
	mov rsi, r15
	add rsi, 1824
	mov rdx, QWORD PTR [r15+1576]
	add rdx, 132
	mov rcx, r15
	add rcx, 2400
	mov r8, r15
	call {vg_hmac_sha512_256_finalize_scratch_avx2}
	xor r14d, r14d
26:
	movzx eax, BYTE PTR [r15+r14*1+2400]
	mov BYTE PTR [r15+r14*1+2432], al
	add r14, 1
	cmp r14, 32
	jne 26b
	mov rdi, r15
	add rdi, 1632
	mov rsi, r15
	add rsi, 2400
	mov rdx, QWORD PTR [r15+1624]
	mov rcx, r15
	add rcx, 2432
	mov r8, r15
	call {vg_pbkdf2_hmac_sha512_256_iterate_avx2}
	mov ecx, 32
	cmp r12, rcx
	jb 27f
	jmp 28f
27:
	mov rcx, r12
28:
	xor r14d, r14d
29:
	movzx eax, BYTE PTR [r15+r14*1+2432]
	mov BYTE PTR [r13+r14*1], al
	add r14, 1
	cmp r14, rcx
	jne 29b
	add r13, rcx
	add rbx, 1
	sub r12, rcx
	jne 24b
23:
	mov rbx, QWORD PTR [r15+1568]
	mov r12, QWORD PTR [r15+1584]
	mov r13, QWORD PTR [r15+1592]
	mov r14, QWORD PTR [r15+1600]
	mov r15, QWORD PTR [r15+1608]
	add rsp, 3128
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
	sub rsp, 3144
	test byte ptr [rsp], 0
	mov ecx, 3072
210:
	vmovdqu YMMWORD PTR [rsp+rcx*1+40], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+8], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	add ecx, -128
	jne 210b
	vmovdqu YMMWORD PTR [rsp+40], ymm0
	vmovdqu YMMWORD PTR [rsp+8], ymm0
	mov QWORD PTR [rsp], r11
	add rsp, 3144
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_pbkdf2_hmac_sha512_256:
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
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 1992
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+2016]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r10, r8
	mov r8, QWORD PTR [rsp+16]
	mov QWORD PTR [r8+432], rbx
	mov QWORD PTR [r8+448], r12
	mov QWORD PTR [r8+456], r13
	mov QWORD PTR [r8+464], r14
	mov QWORD PTR [r8+472], r15
	mov r15, r8
	mov QWORD PTR [r15+440], rcx
	mov QWORD PTR [r15+480], r9
	mov eax, r10d
	sub rax, 1
	mov QWORD PTR [r15+488], rax
	mov rbx, rdi
	mov r14, rsi
	mov r12, rdx
	mov r13, rcx
	cmp r14, 129
	jae 20f
	mov rdx, rbx
	mov rcx, r14
	jmp 21f
20:
	mov rdi, r15
	add rdi, 1072
	call {vg_sha512_256_init_core}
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
	add rdx, 1328
	mov rcx, r15
	call {vg_sha512_finalize_scratch}
	mov rdx, r15
	add rdx, 1328
	mov ecx, 32
21:
	mov rdi, r15
	add rdi, 496
	mov rsi, r15
	add rsi, 688
	mov r8, r15
	call {vg_hmac_sha512_256_init_scratch}
	xor r14d, r14d
22:
	movzx eax, BYTE PTR [r15+r14*1+496]
	mov BYTE PTR [r15+r14*1+880], al
	add r14, 1
	cmp r14, 192
	jne 22b
	mov rdi, r15
	add rdi, 880
	mov esi, 128
	mov rdx, r12
	mov rcx, r13
	mov r8, r15
	call {vg_sha512_update_scratch}
	mov r13, QWORD PTR [r15+480]
	mov r12, QWORD PTR [rsp+8]
	mov ebx, 1
	test r12, r12
	je 23f
24:
	xor r14d, r14d
25:
	movzx eax, BYTE PTR [r15+r14*1+880]
	mov BYTE PTR [r15+r14*1+1072], al
	add r14, 1
	cmp r14, 192
	jne 25b
	mov eax, ebx
	bswap eax
	mov DWORD PTR [r15+1392], eax
	mov rdi, r15
	add rdi, 1072
	mov rsi, QWORD PTR [r15+440]
	add rsi, 128
	mov rdx, r15
	add rdx, 1392
	mov ecx, 4
	mov r8, r15
	call {vg_sha512_update_scratch}
	mov rdi, r15
	add rdi, 1072
	mov rsi, r15
	add rsi, 688
	mov rdx, QWORD PTR [r15+440]
	add rdx, 132
	mov rcx, r15
	add rcx, 1264
	mov r8, r15
	call {vg_hmac_sha512_256_finalize_scratch}
	xor r14d, r14d
26:
	movzx eax, BYTE PTR [r15+r14*1+1264]
	mov BYTE PTR [r15+r14*1+1296], al
	add r14, 1
	cmp r14, 32
	jne 26b
	mov rdi, r15
	add rdi, 496
	mov rsi, r15
	add rsi, 1264
	mov rdx, QWORD PTR [r15+488]
	mov rcx, r15
	add rcx, 1296
	mov r8, r15
	call {vg_pbkdf2_hmac_sha512_256_iterate}
	mov ecx, 32
	cmp r12, rcx
	jb 27f
	jmp 28f
27:
	mov rcx, r12
28:
	xor r14d, r14d
29:
	movzx eax, BYTE PTR [r15+r14*1+1296]
	mov BYTE PTR [r13+r14*1], al
	add r14, 1
	cmp r14, rcx
	jne 29b
	add r13, rcx
	add rbx, 1
	sub r12, rcx
	jne 24b
23:
	mov rbx, QWORD PTR [r15+432]
	mov r12, QWORD PTR [r15+448]
	mov r13, QWORD PTR [r15+456]
	mov r14, QWORD PTR [r15+464]
	mov r15, QWORD PTR [r15+472]
	add rsp, 1992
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
	sub rsp, 2008
	test byte ptr [rsp], 0
	mov ecx, 1984
210:
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	sub ecx, 64
	jne 210b
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 2008
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6
