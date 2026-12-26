// The functions of `src/hkdf.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hkdf_key:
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
	sub rsp, 3104
	test byte ptr [rsp], 0
	mov r11, rcx
	mov rcx, rsi
	mov rsi, rdx
	add rsi, 192
	mov rax, rdx
	mov rdx, rdi
	mov rdi, rax
	mov r8, rsp
	mov r11, QWORD PTR [r11]
	call r11
	add rsp, 3104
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
	sub rsp, 3128
	test byte ptr [rsp], 0
	mov ecx, 3072
20:
	movdqu XMMWORD PTR [rsp+rcx*1+40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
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
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_hkdf_extract:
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp], rax
	call {vg_hkdf_extract_body}
	add rsp, 8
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
	sub rsp, 3560
	test byte ptr [rsp], 0
	mov ecx, 3520
20:
	movdqu XMMWORD PTR [rsp+rcx*1+24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 3560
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

vg_hkdf_expand:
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
	sub rsp, 2200
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], rbx
	mov QWORD PTR [rsp+16], r12
	mov QWORD PTR [rsp+24], r13
	mov QWORD PTR [rsp+32], r14
	mov QWORD PTR [rsp+40], r15
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdx
	mov rbx, rdi
	mov r14, rcx
	mov r12, r8
	mov r13, r9
	mov eax, 1
	mov BYTE PTR [rsp+320], al
	xor r15d, r15d
	test r12, r12
	jne 20f
	jmp 21f
20:
22:
	mov rax, QWORD PTR [rbx]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rbx+8]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rbx+16]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rbx+24]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rbx+32]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rbx+40]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rbx+48]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rbx+56]
	mov QWORD PTR [rsp+120], rax
	mov rdi, rsp
	add rdi, 64
	mov rsi, QWORD PTR [r13+40]
	mov rdx, rsp
	add rdx, 256
	mov rcx, r15
	mov r8, rsp
	add r8, 328
	mov r11, QWORD PTR [r13+8]
	call r11
	mov rdi, rsp
	add rdi, 64
	mov rsi, QWORD PTR [r13+40]
	add rsi, r15
	mov rdx, QWORD PTR [rsp+48]
	mov rcx, QWORD PTR [rsp+56]
	mov r8, rsp
	add r8, 328
	mov r11, QWORD PTR [r13+8]
	call r11
	mov rdi, rsp
	add rdi, 64
	mov rsi, QWORD PTR [r13+40]
	add rsi, r15
	add rsi, QWORD PTR [rsp+56]
	mov rdx, rsp
	add rdx, 320
	mov ecx, 1
	mov r8, rsp
	add r8, 328
	mov r11, QWORD PTR [r13+8]
	call r11
	mov rdi, rsp
	add rdi, 64
	mov rsi, rbx
	add rsi, 192
	mov rdx, QWORD PTR [r13+40]
	add rdx, r15
	add rdx, QWORD PTR [rsp+56]
	add rdx, 1
	mov rcx, rsp
	add rcx, 256
	mov r8, rsp
	add r8, 328
	mov r11, QWORD PTR [r13+16]
	call r11
	mov rax, QWORD PTR [r13+32]
	cmp r12, rax
	jb 23f
	jmp 24f
23:
	mov rax, r12
24:
	xor r8d, r8d
25:
	movzx edx, BYTE PTR [rsp+r8*1+256]
	mov BYTE PTR [r14+r8*1], dl
	add r8, 1
	cmp r8, rax
	jne 25b
	add r14, rax
	sub r12, rax
	mov r15, QWORD PTR [r13+32]
	movzx ecx, BYTE PTR [rsp+320]
	add rcx, 1
	mov BYTE PTR [rsp+320], cl
	test r12, r12
	jne 22b
21:
	mov rbx, QWORD PTR [rsp]
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	mov r14, QWORD PTR [rsp+32]
	mov r15, QWORD PTR [rsp+40]
	add rsp, 2200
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
	sub rsp, 2224
	test byte ptr [rsp], 0
	mov ecx, 2176
26:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 26b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 2224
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
