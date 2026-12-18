// The functions of `src/hkdf.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hkdf_key:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 3104
	.cfi_def_cfa_offset 3120
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3120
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
	.cfi_def_cfa_offset 16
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 3128
	.cfi_def_cfa_offset 3152
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3152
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
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_hkdf_extract:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 3520
	.cfi_def_cfa_offset 3560
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3560
	mov QWORD PTR [rsp], rbx
	mov QWORD PTR [rsp+8], rbp
	mov QWORD PTR [rsp+16], r12
	mov QWORD PTR [rsp+24], r13
	mov rbx, rdx
	mov rbp, rcx
	mov r12, r8
	mov r13, QWORD PTR [rsp+3528]
	mov rdx, rdi
	mov rcx, rsi
	mov rdi, rsp
	add rdi, 32
	mov rsi, rsp
	add rsi, 224
	mov r8, rsp
	add r8, 416
	mov r11, QWORD PTR [r13]
	call r11
	mov rdi, rsp
	add rdi, 32
	mov rsi, QWORD PTR [r13+40]
	mov rdx, rbx
	mov rcx, rbp
	mov r8, rsp
	add r8, 416
	mov r11, QWORD PTR [r13+8]
	call r11
	mov rdi, rsp
	add rdi, 32
	mov rsi, rsp
	add rsi, 224
	mov rdx, QWORD PTR [r13+40]
	add rdx, rbp
	mov rcx, r12
	mov r8, rsp
	add r8, 416
	mov r11, QWORD PTR [r13+16]
	call r11
	mov rbx, QWORD PTR [rsp]
	mov rbp, QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	add rsp, 3520
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 3544
	.cfi_def_cfa_offset 3592
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 3592
	mov ecx, 3520
20:
	movdqu XMMWORD PTR [rsp+rcx*1+8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 3544
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_hkdf_expand:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 2200
	.cfi_def_cfa_offset 2216
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2216
	mov QWORD PTR [rsp], rbx
	mov QWORD PTR [rsp+8], rbp
	mov QWORD PTR [rsp+16], r12
	mov QWORD PTR [rsp+24], r13
	mov QWORD PTR [rsp+32], r14
	mov QWORD PTR [rsp+40], r15
	mov QWORD PTR [rsp+48], rsi
	mov QWORD PTR [rsp+56], rdx
	mov rbx, rdi
	mov rbp, rcx
	mov r12, r8
	mov r13, r9
	mov r14d, 1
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
	mov BYTE PTR [rsp+320], r14b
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
	mov BYTE PTR [rbp+r8*1], dl
	add r8, 1
	cmp r8, rax
	jne 25b
	add rbp, rax
	sub r12, rax
	mov r15, QWORD PTR [r13+32]
	add r14, 1
	test r12, r12
	jne 22b
21:
	mov rbx, QWORD PTR [rsp]
	mov rbp, QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	mov r14, QWORD PTR [rsp+32]
	mov r15, QWORD PTR [rsp+40]
	add rsp, 2200
	.cfi_def_cfa_offset 16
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	mov QWORD PTR [rsp], r11
	sub rsp, 2224
	.cfi_def_cfa_offset 2248
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 2248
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
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
