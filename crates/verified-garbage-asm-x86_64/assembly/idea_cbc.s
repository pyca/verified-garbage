// The functions of `src/idea_cbc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_cbc_encrypt_chained:
	lea rsp, [rsp-184]
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+112], rbx
	mov QWORD PTR [r9+120], rbp
	mov QWORD PTR [r9+128], r12
	mov QWORD PTR [r9+136], r13
	mov QWORD PTR [r9+144], r14
	mov QWORD PTR [r9+152], r15
	movq xmm15, rsi
	test rcx, rcx
	je 20f
	mov rax, QWORD PTR [rdx]
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rdx], rax
	jmp 21f
20:
21:
	mov r12, rdx
	mov r13, rcx
	call {vg_idea_mode_prepare}
	test r13, r13
	je 22f
24:
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [r9], rax
	call {vg_idea_mode_crypt}
	mov rax, QWORD PTR [r9]
	mov QWORD PTR [r12], rax
	sub r13, 1
	je 25f
	mov rax, QWORD PTR [r12+8]
	xor rax, QWORD PTR [r9]
	mov QWORD PTR [r12+8], rax
	jmp 26f
25:
26:
	add r12, 8
	test r13, r13
	jne 24b
	movq rax, xmm15
	mov rbp, QWORD PTR [r9]
	mov QWORD PTR [rax], rbp
	jmp 23f
22:
23:
	mov rbx, QWORD PTR [r9+112]
	mov rbp, QWORD PTR [r9+120]
	mov r12, QWORD PTR [r9+128]
	mov r13, QWORD PTR [r9+136]
	mov r14, QWORD PTR [r9+144]
	mov r15, QWORD PTR [r9+152]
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
	lea rsp, [rsp+184]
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
	lea rsp, [rsp-8]
	lea rsp, [rsp-184]
	movdqu XMMWORD PTR [rsp+8], xmm0
	lea rsp, [rsp+184]
	lea rsp, [rsp+8]
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_idea_cbc_decrypt_chained:
	lea rsp, [rsp-184]
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+112], rbx
	mov QWORD PTR [r9+120], rbp
	mov QWORD PTR [r9+128], r12
	mov QWORD PTR [r9+136], r13
	mov QWORD PTR [r9+144], r14
	mov QWORD PTR [r9+152], r15
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [r9+160], rax
	test rcx, rcx
	je 20f
	mov rax, rcx
	sub rax, 1
	shl rax, 3
	add rax, rdx
	mov rbx, QWORD PTR [rax]
	mov QWORD PTR [rsi], rbx
	jmp 21f
20:
21:
	mov r12, rdx
	mov r13, rcx
	call {vg_idea_mode_prepare}
	test r13, r13
	je 22f
24:
	mov rcx, 1
	cmp r13, 1
	jb 25f
	jmp 26f
25:
	mov rcx, r13
26:
	mov rax, r9
	add rax, 0
	mov rbx, r12
	mov r10, rcx
27:
	mov rbp, QWORD PTR [rbx]
	mov QWORD PTR [rax], rbp
	add rax, 8
	add rbx, 8
	sub rcx, 1
	jne 27b
	call {vg_idea_mode_crypt}
	mov rcx, 1
	cmp r13, 1
	jb 28f
	jmp 29f
28:
	mov rcx, r13
29:
	mov rax, r9
	add rax, 0
	mov rbx, r12
	mov r10, rcx
210:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [r9+160]
	mov QWORD PTR [rax], rbp
	mov rbp, QWORD PTR [rbx]
	mov QWORD PTR [r9+160], rbp
	mov rbp, QWORD PTR [rax]
	mov QWORD PTR [rbx], rbp
	add rax, 8
	add rbx, 8
	sub rcx, 1
	jne 210b
	mov r12, rbx
	sub r13, r10
	jne 24b
	jmp 23f
22:
23:
	mov rbx, QWORD PTR [r9+112]
	mov rbp, QWORD PTR [r9+120]
	mov r12, QWORD PTR [r9+128]
	mov r13, QWORD PTR [r9+136]
	mov r14, QWORD PTR [r9+144]
	mov r15, QWORD PTR [r9+152]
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
	lea rsp, [rsp+184]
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
	lea rsp, [rsp-8]
	lea rsp, [rsp-184]
	movdqu XMMWORD PTR [rsp+8], xmm0
	lea rsp, [rsp+184]
	lea rsp, [rsp+8]
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
