// The functions of `src/idea_cfb.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_cfb64_encrypt:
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
	sub rsp, 184
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+112], rbx
	mov QWORD PTR [r9+120], r12
	mov QWORD PTR [r9+128], r13
	mov QWORD PTR [r9+136], r14
	mov QWORD PTR [r9+144], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	call {vg_idea_mode_prepare}
	movq rax, xmm15
	mov r11, QWORD PTR [rax]
	mov QWORD PTR [r9], r11
	test r13, r13
	je 20f
21:
	call {vg_idea_mode_crypt}
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov r11, QWORD PTR [r9]
	mov QWORD PTR [rax], r11
	mov rbx, QWORD PTR [r9+112]
	mov r12, QWORD PTR [r9+120]
	mov r13, QWORD PTR [r9+128]
	mov r14, QWORD PTR [r9+136]
	mov r15, QWORD PTR [r9+144]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	add rsp, 184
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
	sub rsp, 184
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 184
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

vg_idea_cfb64_decrypt:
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
	sub rsp, 184
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+112], rbx
	mov QWORD PTR [r9+120], r12
	mov QWORD PTR [r9+128], r13
	mov QWORD PTR [r9+136], r14
	mov QWORD PTR [r9+144], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	call {vg_idea_mode_prepare}
	movq rax, xmm15
	mov r11, QWORD PTR [rax]
	mov QWORD PTR [r9], r11
	test r13, r13
	je 20f
21:
	call {vg_idea_mode_crypt}
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r9]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 1
	jne 21b
20:
	movq rax, xmm15
	mov r11, QWORD PTR [r9]
	mov QWORD PTR [rax], r11
	mov rbx, QWORD PTR [r9+112]
	mov r12, QWORD PTR [r9+120]
	mov r13, QWORD PTR [r9+128]
	mov r14, QWORD PTR [r9+136]
	mov r15, QWORD PTR [r9+144]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	add rsp, 184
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
	sub rsp, 184
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 184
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

vg_idea_cfb64_encrypt_final:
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
	sub rsp, 184
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+112], rbx
	mov QWORD PTR [r9+120], r12
	mov QWORD PTR [r9+128], r13
	mov QWORD PTR [r9+136], r14
	mov QWORD PTR [r9+144], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	call {vg_idea_mode_prepare}
	movq rax, xmm15
	mov r11, QWORD PTR [rax]
	mov QWORD PTR [r9], r11
	test r13, r13
	je 20f
21:
	call {vg_idea_mode_crypt}
	cmp r13, 8
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 8
	jmp 23f
22:
	mov rax, r9
	add rax, 0
24:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [r12]
	xor rcx, r10
	mov BYTE PTR [r12], cl
	add rax, 1
	add r12, 1
	sub r13, 1
	jne 24b
23:
	jne 21b
20:
	movq rax, xmm15
	mov r11, QWORD PTR [r9]
	mov QWORD PTR [rax], r11
	mov rbx, QWORD PTR [r9+112]
	mov r12, QWORD PTR [r9+120]
	mov r13, QWORD PTR [r9+128]
	mov r14, QWORD PTR [r9+136]
	mov r15, QWORD PTR [r9+144]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	add rsp, 184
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
	sub rsp, 184
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 184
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

vg_idea_cfb64_decrypt_final:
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
	sub rsp, 184
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+112], rbx
	mov QWORD PTR [r9+120], r12
	mov QWORD PTR [r9+128], r13
	mov QWORD PTR [r9+136], r14
	mov QWORD PTR [r9+144], r15
	movq xmm15, rsi
	mov r12, rdx
	mov r13, rcx
	call {vg_idea_mode_prepare}
	movq rax, xmm15
	mov r11, QWORD PTR [rax]
	mov QWORD PTR [r9], r11
	test r13, r13
	je 20f
21:
	call {vg_idea_mode_crypt}
	cmp r13, 8
	jb 22f
	mov rax, QWORD PTR [r12]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	mov rax, QWORD PTR [r9]
	xor rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	add r12, 8
	sub r13, 8
	jmp 23f
22:
	mov rax, r9
	add rax, 0
24:
	movzx r10d, BYTE PTR [rax]
	movzx ecx, BYTE PTR [r12]
	xor rcx, r10
	mov BYTE PTR [r12], cl
	add rax, 1
	add r12, 1
	sub r13, 1
	jne 24b
23:
	jne 21b
20:
	movq rax, xmm15
	mov r11, QWORD PTR [r9]
	mov QWORD PTR [rax], r11
	mov rbx, QWORD PTR [r9+112]
	mov r12, QWORD PTR [r9+120]
	mov r13, QWORD PTR [r9+128]
	mov r14, QWORD PTR [r9+136]
	mov r15, QWORD PTR [r9+144]
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	add rsp, 184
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
	sub rsp, 184
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 184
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
