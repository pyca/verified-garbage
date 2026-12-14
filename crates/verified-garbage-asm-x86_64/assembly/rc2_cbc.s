// The functions of `src/rc2_cbc.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_cbc_encrypt_chained:
	sub rsp, 520
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+264], rbx
	mov QWORD PTR [r8+272], rbp
	mov rbx, rsi
	mov rbp, rcx
	mov rsi, rdx
	mov rdx, r8
	cmp rbp, 0
	je 20f
21:
	mov rax, QWORD PTR [rsi]
	xor rax, QWORD PTR [rbx]
	mov QWORD PTR [rsi], rax
	call {vg_rc2_encrypt_block}
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx], rax
	add rsi, 8
	sub rbp, 1
	jne 21b
20:
	mov rbx, QWORD PTR [rdx+264]
	mov rbp, QWORD PTR [rdx+272]
	pxor xmm0, xmm0
	mov r11d, 0
	mov rcx, rsp
	add rcx, 512
22:
	sub rcx, 64
	movdqu XMMWORD PTR [rcx+8], xmm0
	movdqu XMMWORD PTR [rcx+24], xmm0
	movdqu XMMWORD PTR [rcx+40], xmm0
	movdqu XMMWORD PTR [rcx+56], xmm0
	cmp rcx, rsp
	jne 22b
	add rsp, 520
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
	sub rsp, 520
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 520
	add rsp, 8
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

vg_rc2_cbc_decrypt_chained:
	sub rsp, 520
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+264], rbx
	mov QWORD PTR [r8+272], rbp
	mov rbx, rsi
	mov rbp, rcx
	mov rsi, rdx
	mov rdx, r8
	cmp rbp, 0
	je 20f
21:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdx+256], rax
	call {vg_rc2_decrypt_block}
	mov rax, QWORD PTR [rsi]
	xor rax, QWORD PTR [rbx]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdx+256]
	mov QWORD PTR [rbx], rax
	add rsi, 8
	sub rbp, 1
	jne 21b
20:
	mov rbx, QWORD PTR [rdx+264]
	mov rbp, QWORD PTR [rdx+272]
	pxor xmm0, xmm0
	mov r11d, 0
	mov rcx, rsp
	add rcx, 512
22:
	sub rcx, 64
	movdqu XMMWORD PTR [rcx+8], xmm0
	movdqu XMMWORD PTR [rcx+24], xmm0
	movdqu XMMWORD PTR [rcx+40], xmm0
	movdqu XMMWORD PTR [rcx+56], xmm0
	cmp rcx, rsp
	jne 22b
	add rsp, 520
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
	sub rsp, 520
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 520
	add rsp, 8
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
