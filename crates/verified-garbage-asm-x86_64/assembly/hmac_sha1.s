// The functions of `src/hmac_sha1.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_sha1_init_shani:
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
	cmp rcx, 65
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
	call {vg_sha1_init_core}
	mov rdi, r12
	call {vg_sha1_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+20], xmm0
	movdqu XMMWORD PTR [rbx+36], xmm0
	movdqu XMMWORD PTR [rbx+52], xmm0
	movdqu XMMWORD PTR [rbx+68], xmm0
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
	and r10, 48
	movdqu XMMWORD PTR [rbx+r10*1+20], xmm1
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
	and r10, 63
	mov BYTE PTR [rbx+r10*1+20], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+20]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+20], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+36]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+36], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+52]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+52], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+68]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+68], xmm2
	mov rsi, rbx
	add rsi, 20
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, r12
	mov rsi, r12
	add rsi, 20
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	add rsp, 104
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
	sub rsp, 112
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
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
	sub rsp, 816
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+136], rbx
	mov QWORD PTR [r8+152], r12
	mov QWORD PTR [r8+160], r13
	mov QWORD PTR [r8+168], r14
	mov QWORD PTR [r8+176], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 65
	jae 26f
	mov rdx, rbx
	mov rcx, r14
	jmp 27f
26:
	mov rdi, r15
	add rdi, 452
	call {vg_sha1_init_core}
	mov rdi, r15
	add rdi, 452
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha1_update_scratch_shani}
	mov rdi, r15
	add rdi, 452
	mov rsi, r14
	mov rdx, r15
	add rdx, 576
	mov rcx, r15
	call {vg_sha1_finalize_scratch_shani}
	mov rdx, r15
	add rdx, 576
	mov ecx, 20
27:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha1_init_scratch_shani}
	mov rbx, QWORD PTR [r15+136]
	mov r12, QWORD PTR [r15+152]
	mov r13, QWORD PTR [r15+160]
	mov r14, QWORD PTR [r15+168]
	mov r15, QWORD PTR [r15+176]
	add rsp, 816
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
	sub rsp, 832
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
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
	add rsp, 832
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

vg_hmac_sha1_init_avx_bmi:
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
	cmp rcx, 65
	jae 20f
	sub rsp, 216
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+160], rbx
	mov QWORD PTR [r8+176], r12
	mov QWORD PTR [r8+184], r13
	mov QWORD PTR [r8+192], r14
	mov QWORD PTR [r8+200], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, r8
	mov r14, rdx
	mov r13, rcx
	mov rdi, rbx
	call {vg_sha1_init_core}
	mov rdi, r12
	call {vg_sha1_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+20], xmm0
	movdqu XMMWORD PTR [rbx+36], xmm0
	movdqu XMMWORD PTR [rbx+52], xmm0
	movdqu XMMWORD PTR [rbx+68], xmm0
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
	and r10, 48
	movdqu XMMWORD PTR [rbx+r10*1+20], xmm1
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
	and r10, 63
	mov BYTE PTR [rbx+r10*1+20], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+20]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+20], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+36]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+36], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+52]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+52], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+68]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+68], xmm2
	mov rsi, rbx
	add rsi, 20
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_avx_bmi}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, r12
	mov rsi, r12
	add rsi, 20
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_avx_bmi}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, QWORD PTR [r15+160]
	mov r12, QWORD PTR [r15+176]
	mov r13, QWORD PTR [r15+184]
	mov r14, QWORD PTR [r15+192]
	mov r15, QWORD PTR [r15+200]
	add rsp, 216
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
	sub rsp, 224
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+192], ymm0
	vmovdqu YMMWORD PTR [rsp+160], ymm0
	vmovdqu YMMWORD PTR [rsp+128], ymm0
	vmovdqu YMMWORD PTR [rsp+96], ymm0
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 224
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
	sub rsp, 928
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+248], rbx
	mov QWORD PTR [r8+264], r12
	mov QWORD PTR [r8+272], r13
	mov QWORD PTR [r8+280], r14
	mov QWORD PTR [r8+288], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 65
	jae 26f
	mov rdx, rbx
	mov rcx, r14
	jmp 27f
26:
	mov rdi, r15
	add rdi, 564
	call {vg_sha1_init_core}
	mov rdi, r15
	add rdi, 564
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha1_update_scratch_avx_bmi}
	mov rdi, r15
	add rdi, 564
	mov rsi, r14
	mov rdx, r15
	add rdx, 688
	mov rcx, r15
	call {vg_sha1_finalize_scratch_avx_bmi}
	mov rdx, r15
	add rdx, 688
	mov ecx, 20
27:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha1_init_scratch_avx_bmi}
	mov rbx, QWORD PTR [r15+248]
	mov r12, QWORD PTR [r15+264]
	mov r13, QWORD PTR [r15+272]
	mov r14, QWORD PTR [r15+280]
	mov r15, QWORD PTR [r15+288]
	add rsp, 928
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
	sub rsp, 944
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+912], ymm0
	vmovdqu YMMWORD PTR [rsp+880], ymm0
	vmovdqu YMMWORD PTR [rsp+848], ymm0
	vmovdqu YMMWORD PTR [rsp+816], ymm0
	vmovdqu YMMWORD PTR [rsp+784], ymm0
	vmovdqu YMMWORD PTR [rsp+752], ymm0
	vmovdqu YMMWORD PTR [rsp+720], ymm0
	vmovdqu YMMWORD PTR [rsp+688], ymm0
	vmovdqu YMMWORD PTR [rsp+656], ymm0
	vmovdqu YMMWORD PTR [rsp+624], ymm0
	vmovdqu YMMWORD PTR [rsp+592], ymm0
	vmovdqu YMMWORD PTR [rsp+560], ymm0
	vmovdqu YMMWORD PTR [rsp+528], ymm0
	vmovdqu YMMWORD PTR [rsp+496], ymm0
	vmovdqu YMMWORD PTR [rsp+464], ymm0
	vmovdqu YMMWORD PTR [rsp+432], ymm0
	vmovdqu YMMWORD PTR [rsp+400], ymm0
	vmovdqu YMMWORD PTR [rsp+368], ymm0
	vmovdqu YMMWORD PTR [rsp+336], ymm0
	vmovdqu YMMWORD PTR [rsp+304], ymm0
	vmovdqu YMMWORD PTR [rsp+272], ymm0
	vmovdqu YMMWORD PTR [rsp+240], ymm0
	vmovdqu YMMWORD PTR [rsp+208], ymm0
	vmovdqu YMMWORD PTR [rsp+176], ymm0
	vmovdqu YMMWORD PTR [rsp+144], ymm0
	vmovdqu YMMWORD PTR [rsp+112], ymm0
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 944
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

vg_hmac_sha1_init:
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
	cmp rcx, 65
	jae 20f
	sub rsp, 216
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+160], rbx
	mov QWORD PTR [r8+176], r12
	mov QWORD PTR [r8+184], r13
	mov QWORD PTR [r8+192], r14
	mov QWORD PTR [r8+200], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, r8
	mov r14, rdx
	mov r13, rcx
	mov rdi, rbx
	call {vg_sha1_init_core}
	mov rdi, r12
	call {vg_sha1_init_core}
	movabs rax, 3906369333256140342
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu XMMWORD PTR [rbx+20], xmm0
	movdqu XMMWORD PTR [rbx+36], xmm0
	movdqu XMMWORD PTR [rbx+52], xmm0
	movdqu XMMWORD PTR [rbx+68], xmm0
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
	and r10, 48
	movdqu XMMWORD PTR [rbx+r10*1+20], xmm1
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
	and r10, 63
	mov BYTE PTR [rbx+r10*1+20], al
	add r14, 1
	cmp r14, r13
	jne 25b
24:
	movabs rax, 7668058320836127338
	movq xmm1, rax
	punpcklqdq xmm1, xmm1
	movdqu xmm2, XMMWORD PTR [rbx+20]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+20], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+36]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+36], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+52]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+52], xmm2
	movdqu xmm2, XMMWORD PTR [rbx+68]
	pxor xmm2, xmm1
	movdqu XMMWORD PTR [r12+68], xmm2
	mov rsi, rbx
	add rsi, 20
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, r12
	mov rsi, r12
	add rsi, 20
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rbx, QWORD PTR [r15+160]
	mov r12, QWORD PTR [r15+176]
	mov r13, QWORD PTR [r15+184]
	mov r14, QWORD PTR [r15+192]
	mov r15, QWORD PTR [r15+200]
	add rsp, 216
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
	sub rsp, 224
	test byte ptr [rsp], 0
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
	add rsp, 224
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
	sub rsp, 928
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+248], rbx
	mov QWORD PTR [r8+264], r12
	mov QWORD PTR [r8+272], r13
	mov QWORD PTR [r8+280], r14
	mov QWORD PTR [r8+288], r15
	mov r15, r8
	mov rbx, rdx
	mov r14, rcx
	mov r12, rdi
	mov r13, rsi
	cmp r14, 65
	jae 26f
	mov rdx, rbx
	mov rcx, r14
	jmp 27f
26:
	mov rdi, r15
	add rdi, 564
	call {vg_sha1_init_core}
	mov rdi, r15
	add rdi, 564
	xor esi, esi
	mov rdx, rbx
	mov rcx, r14
	mov r8, r15
	call {vg_sha1_update_scratch}
	mov rdi, r15
	add rdi, 564
	mov rsi, r14
	mov rdx, r15
	add rdx, 688
	mov rcx, r15
	call {vg_sha1_finalize_scratch}
	mov rdx, r15
	add rdx, 688
	mov ecx, 20
27:
	mov rdi, r12
	mov rsi, r13
	mov r8, r15
	call {vg_hmac_sha1_init_scratch}
	mov rbx, QWORD PTR [r15+248]
	mov r12, QWORD PTR [r15+264]
	mov r13, QWORD PTR [r15+272]
	mov r14, QWORD PTR [r15+280]
	mov r15, QWORD PTR [r15+288]
	add rsp, 928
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
	sub rsp, 944
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+928], xmm0
	movdqu XMMWORD PTR [rsp+912], xmm0
	movdqu XMMWORD PTR [rsp+896], xmm0
	movdqu XMMWORD PTR [rsp+880], xmm0
	movdqu XMMWORD PTR [rsp+864], xmm0
	movdqu XMMWORD PTR [rsp+848], xmm0
	movdqu XMMWORD PTR [rsp+832], xmm0
	movdqu XMMWORD PTR [rsp+816], xmm0
	movdqu XMMWORD PTR [rsp+800], xmm0
	movdqu XMMWORD PTR [rsp+784], xmm0
	movdqu XMMWORD PTR [rsp+768], xmm0
	movdqu XMMWORD PTR [rsp+752], xmm0
	movdqu XMMWORD PTR [rsp+736], xmm0
	movdqu XMMWORD PTR [rsp+720], xmm0
	movdqu XMMWORD PTR [rsp+704], xmm0
	movdqu XMMWORD PTR [rsp+688], xmm0
	movdqu XMMWORD PTR [rsp+672], xmm0
	movdqu XMMWORD PTR [rsp+656], xmm0
	movdqu XMMWORD PTR [rsp+640], xmm0
	movdqu XMMWORD PTR [rsp+624], xmm0
	movdqu XMMWORD PTR [rsp+608], xmm0
	movdqu XMMWORD PTR [rsp+592], xmm0
	movdqu XMMWORD PTR [rsp+576], xmm0
	movdqu XMMWORD PTR [rsp+560], xmm0
	movdqu XMMWORD PTR [rsp+544], xmm0
	movdqu XMMWORD PTR [rsp+528], xmm0
	movdqu XMMWORD PTR [rsp+512], xmm0
	movdqu XMMWORD PTR [rsp+496], xmm0
	movdqu XMMWORD PTR [rsp+480], xmm0
	movdqu XMMWORD PTR [rsp+464], xmm0
	movdqu XMMWORD PTR [rsp+448], xmm0
	movdqu XMMWORD PTR [rsp+432], xmm0
	movdqu XMMWORD PTR [rsp+416], xmm0
	movdqu XMMWORD PTR [rsp+400], xmm0
	movdqu XMMWORD PTR [rsp+384], xmm0
	movdqu XMMWORD PTR [rsp+368], xmm0
	movdqu XMMWORD PTR [rsp+352], xmm0
	movdqu XMMWORD PTR [rsp+336], xmm0
	movdqu XMMWORD PTR [rsp+320], xmm0
	movdqu XMMWORD PTR [rsp+304], xmm0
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
	add rsp, 944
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

vg_hmac_sha1_finalize_shani:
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
	sub rsp, 144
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
	call {vg_sha1_finalize_scratch_shani}
	mov eax, DWORD PTR [r12]
	mov DWORD PTR [rbx], eax
	mov eax, DWORD PTR [r12+4]
	mov DWORD PTR [rbx+4], eax
	mov eax, DWORD PTR [r12+8]
	mov DWORD PTR [rbx+8], eax
	mov eax, DWORD PTR [r12+12]
	mov DWORD PTR [rbx+12], eax
	mov eax, DWORD PTR [r12+16]
	mov DWORD PTR [rbx+16], eax
	mov eax, DWORD PTR [r15+96]
	mov DWORD PTR [rbx+20], eax
	mov eax, DWORD PTR [r15+100]
	mov DWORD PTR [rbx+24], eax
	mov eax, DWORD PTR [r15+104]
	mov DWORD PTR [rbx+28], eax
	mov eax, DWORD PTR [r15+108]
	mov DWORD PTR [rbx+32], eax
	mov eax, DWORD PTR [r15+112]
	mov DWORD PTR [rbx+36], eax
	mov r11, rbx
	add r11, 20
	mov eax, 128
	mov DWORD PTR [r11+20], eax
	xor eax, eax
	mov DWORD PTR [r11+24], eax
	mov DWORD PTR [r11+28], eax
	mov DWORD PTR [r11+32], eax
	mov DWORD PTR [r11+36], eax
	mov DWORD PTR [r11+40], eax
	mov DWORD PTR [r11+44], eax
	mov DWORD PTR [r11+48], eax
	mov DWORD PTR [r11+52], eax
	mov r12d, 84
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+76], rax
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov r11, r13
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [r11+16], eax
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	add rsp, 144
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
	sub rsp, 152
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	add rsp, 152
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

vg_hmac_sha1_finalize_avx_bmi:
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
	sub rsp, 256
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+160], rbx
	mov QWORD PTR [r8+176], r12
	mov QWORD PTR [r8+184], r13
	mov QWORD PTR [r8+192], r14
	mov QWORD PTR [r8+200], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rcx
	mov r15, r8
	mov rsi, rdx
	mov rdx, r15
	add rdx, 208
	mov rcx, r15
	call {vg_sha1_finalize_scratch_avx_bmi}
	mov eax, DWORD PTR [r12]
	mov DWORD PTR [rbx], eax
	mov eax, DWORD PTR [r12+4]
	mov DWORD PTR [rbx+4], eax
	mov eax, DWORD PTR [r12+8]
	mov DWORD PTR [rbx+8], eax
	mov eax, DWORD PTR [r12+12]
	mov DWORD PTR [rbx+12], eax
	mov eax, DWORD PTR [r12+16]
	mov DWORD PTR [rbx+16], eax
	mov eax, DWORD PTR [r15+208]
	mov DWORD PTR [rbx+20], eax
	mov eax, DWORD PTR [r15+212]
	mov DWORD PTR [rbx+24], eax
	mov eax, DWORD PTR [r15+216]
	mov DWORD PTR [rbx+28], eax
	mov eax, DWORD PTR [r15+220]
	mov DWORD PTR [rbx+32], eax
	mov eax, DWORD PTR [r15+224]
	mov DWORD PTR [rbx+36], eax
	mov r11, rbx
	add r11, 20
	mov eax, 128
	mov DWORD PTR [r11+20], eax
	xor eax, eax
	mov DWORD PTR [r11+24], eax
	mov DWORD PTR [r11+28], eax
	mov DWORD PTR [r11+32], eax
	mov DWORD PTR [r11+36], eax
	mov DWORD PTR [r11+40], eax
	mov DWORD PTR [r11+44], eax
	mov DWORD PTR [r11+48], eax
	mov DWORD PTR [r11+52], eax
	mov r12d, 84
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+76], rax
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_avx_bmi}
	mov rbx, rdi
	mov r15, rcx
	mov r11, r13
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [r11+16], eax
	mov rbx, QWORD PTR [r15+160]
	mov r12, QWORD PTR [r15+176]
	mov r13, QWORD PTR [r15+184]
	mov r14, QWORD PTR [r15+192]
	mov r15, QWORD PTR [r15+200]
	add rsp, 256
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
	sub rsp, 264
	test byte ptr [rsp], 0
	vmovdqu YMMWORD PTR [rsp+232], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	add rsp, 264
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

vg_hmac_sha1_finalize:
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
	sub rsp, 256
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+160], rbx
	mov QWORD PTR [r8+176], r12
	mov QWORD PTR [r8+184], r13
	mov QWORD PTR [r8+192], r14
	mov QWORD PTR [r8+200], r15
	mov rbx, rdi
	mov r12, rsi
	mov r13, rcx
	mov r15, r8
	mov rsi, rdx
	mov rdx, r15
	add rdx, 208
	mov rcx, r15
	call {vg_sha1_finalize_scratch}
	mov eax, DWORD PTR [r12]
	mov DWORD PTR [rbx], eax
	mov eax, DWORD PTR [r12+4]
	mov DWORD PTR [rbx+4], eax
	mov eax, DWORD PTR [r12+8]
	mov DWORD PTR [rbx+8], eax
	mov eax, DWORD PTR [r12+12]
	mov DWORD PTR [rbx+12], eax
	mov eax, DWORD PTR [r12+16]
	mov DWORD PTR [rbx+16], eax
	mov eax, DWORD PTR [r15+208]
	mov DWORD PTR [rbx+20], eax
	mov eax, DWORD PTR [r15+212]
	mov DWORD PTR [rbx+24], eax
	mov eax, DWORD PTR [r15+216]
	mov DWORD PTR [rbx+28], eax
	mov eax, DWORD PTR [r15+220]
	mov DWORD PTR [rbx+32], eax
	mov eax, DWORD PTR [r15+224]
	mov DWORD PTR [rbx+36], eax
	mov r11, rbx
	add r11, 20
	mov eax, 128
	mov DWORD PTR [r11+20], eax
	xor eax, eax
	mov DWORD PTR [r11+24], eax
	mov DWORD PTR [r11+28], eax
	mov DWORD PTR [r11+32], eax
	mov DWORD PTR [r11+36], eax
	mov DWORD PTR [r11+40], eax
	mov DWORD PTR [r11+44], eax
	mov DWORD PTR [r11+48], eax
	mov DWORD PTR [r11+52], eax
	mov r12d, 84
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+76], rax
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress}
	mov rbx, rdi
	mov r15, rcx
	mov r11, r13
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [r11+16], eax
	mov rbx, QWORD PTR [r15+160]
	mov r12, QWORD PTR [r15+176]
	mov r13, QWORD PTR [r15+184]
	mov r14, QWORD PTR [r15+192]
	mov r15, QWORD PTR [r15+200]
	add rsp, 256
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
	sub rsp, 264
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	add rsp, 264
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
