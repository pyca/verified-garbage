// The functions of `src/aes.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_expand_key_aesni:
	.cfi_startproc
	pcmpeqd xmm5, xmm5
	psrld xmm5, 31
	movdqa xmm6, xmm5
	paddd xmm6, xmm6
	movdqa xmm7, xmm6
	paddd xmm7, xmm7
	movdqa xmm8, xmm7
	paddd xmm8, xmm8
	movdqa xmm9, xmm8
	paddd xmm9, xmm9
	movdqa xmm10, xmm9
	paddd xmm10, xmm10
	movdqa xmm11, xmm10
	paddd xmm11, xmm11
	movdqa xmm12, xmm11
	paddd xmm12, xmm12
	cmp rsi, 24
	je 20f
	cmp rsi, 32
	je 22f
	movdqa xmm13, xmm5
	pxor xmm13, xmm6
	pxor xmm13, xmm8
	pxor xmm13, xmm9
	movdqa xmm14, xmm13
	paddd xmm14, xmm14
	movabs rax, 868928702305472013
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu xmm1, XMMWORD PTR [rdi]
	movdqu XMMWORD PTR [rdx], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm5
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+16], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm6
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+32], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm7
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+48], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm8
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+64], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm9
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+80], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm10
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+96], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm11
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+112], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm12
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+128], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm13
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+144], xmm1
	movdqa xmm3, xmm1
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm14
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+160], xmm1
	jmp 23f
22:
	movabs rax, 868928702305472013
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	pxor xmm15, xmm15
	movdqu xmm1, XMMWORD PTR [rdi]
	movdqu xmm2, XMMWORD PTR [rdi+16]
	movdqu XMMWORD PTR [rdx], xmm1
	movdqu XMMWORD PTR [rdx+16], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm5
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+32], xmm1
	pshufd xmm3, xmm1, 255
	aesenclast xmm3, xmm15
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	movdqa xmm4, xmm2
	pslldq xmm4, 8
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+48], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm6
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+64], xmm1
	pshufd xmm3, xmm1, 255
	aesenclast xmm3, xmm15
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	movdqa xmm4, xmm2
	pslldq xmm4, 8
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+80], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm7
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+96], xmm1
	pshufd xmm3, xmm1, 255
	aesenclast xmm3, xmm15
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	movdqa xmm4, xmm2
	pslldq xmm4, 8
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+112], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm8
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+128], xmm1
	pshufd xmm3, xmm1, 255
	aesenclast xmm3, xmm15
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	movdqa xmm4, xmm2
	pslldq xmm4, 8
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+144], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm9
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+160], xmm1
	pshufd xmm3, xmm1, 255
	aesenclast xmm3, xmm15
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	movdqa xmm4, xmm2
	pslldq xmm4, 8
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+176], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm10
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+192], xmm1
	pshufd xmm3, xmm1, 255
	aesenclast xmm3, xmm15
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	movdqa xmm4, xmm2
	pslldq xmm4, 8
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+208], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm11
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+224], xmm1
23:
	jmp 21f
20:
	movabs rax, 290207319600858629
	movq xmm0, rax
	punpcklqdq xmm0, xmm0
	movdqu xmm1, XMMWORD PTR [rdi]
	movdqu xmm2, XMMWORD PTR [rdi+8]
	psrldq xmm2, 8
	movdqu XMMWORD PTR [rdx], xmm1
	movdqu XMMWORD PTR [rdx+16], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm5
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+24], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+40], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm6
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+48], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+64], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm7
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+72], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+88], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm8
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+96], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+112], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm9
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+120], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+136], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm10
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+144], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+160], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm11
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+168], xmm1
	pshufd xmm3, xmm1, 255
	movdqa xmm4, xmm2
	pslldq xmm4, 4
	pxor xmm2, xmm4
	pxor xmm2, xmm3
	movdqu XMMWORD PTR [rdx+184], xmm2
	movdqa xmm3, xmm2
	pshufb xmm3, xmm0
	aesenclast xmm3, xmm12
	movdqa xmm4, xmm1
	pslldq xmm4, 4
	pxor xmm1, xmm4
	movdqa xmm4, xmm1
	pslldq xmm4, 8
	pxor xmm1, xmm4
	pxor xmm1, xmm3
	movdqu XMMWORD PTR [rdx+192], xmm1
21:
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
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.cfi_endproc
	.p2align 6

vg_aes_expand_key:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 520
	.cfi_def_cfa_offset 536
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 536
	mov rcx, rsp
	add rcx, 8
	mov r9, rcx
	mov QWORD PTR [r9+384], rbx
	mov QWORD PTR [r9+392], rbp
	mov QWORD PTR [r9+400], r12
	mov QWORD PTR [r9+408], r13
	mov QWORD PTR [r9+416], r14
	mov QWORD PTR [r9+424], r15
	mov r8, rsi
20:
	mov eax, DWORD PTR [rdi]
	mov DWORD PTR [rdx], eax
	add rdi, 4
	add rdx, 4
	sub r8, 4
	jne 20b
	mov r10d, 1
	mov QWORD PTR [r9+432], r10
	xor r8d, r8d
	mov rdi, rsi
	add rdi, rsi
	add rdi, rsi
	add rdi, 112
21:
	mov eax, DWORD PTR [rdx-4]
	test r8, r8
	je 22f
	mov r10, rsi
	add r10, r8
	cmp r10, 48
	je 24f
	jmp 25f
24:
	mov rbx, rax
	shr rbx, 1
	mov rcx, rax
	shr rcx, 2
	mov rbp, rax
	shr rbp, 3
	mov r10, rax
	shr r10, 4
	mov r11, rax
	shr r11, 5
	mov r12, rax
	shr r12, 6
	mov r13, rax
	shr r13, 7
	mov r14, -1
	mov QWORD PTR [r9], r14
	xor rcx, r11
	mov r14, rcx
	xor r14, rbx
	mov r15, r14
	xor r15, r12
	xor rax, r14
	xor rbp, r15
	xor rbp, r13
	mov QWORD PTR [r9+8], r12
	mov r12, rbp
	xor r12, rcx
	mov QWORD PTR [r9+16], rcx
	mov rcx, r12
	xor rcx, rax
	xor r11, rcx
	mov QWORD PTR [r9+24], r14
	mov r14, rax
	xor r14, r13
	mov QWORD PTR [r9+32], rax
	mov rax, rcx
	xor rax, r10
	mov QWORD PTR [r9+40], r14
	mov r14, rcx
	xor r14, r15
	mov QWORD PTR [r9+48], r14
	mov r14, r11
	xor r14, r13
	mov QWORD PTR [r9+56], r13
	mov r13, rax
	xor r13, r14
	mov QWORD PTR [r9+64], r11
	mov r11, rax
	and r11, rcx
	mov QWORD PTR [r9+72], rcx
	mov rcx, r12
	xor rcx, r10
	xor r10, rbp
	xor rbp, rax
	mov QWORD PTR [r9+80], rax
	mov rax, r14
	and rax, r15
	mov QWORD PTR [r9+88], r15
	mov r15, rcx
	and r15, rbp
	xor rbx, rcx
	xor rax, r15
	mov QWORD PTR [r9+96], rbp
	mov rbp, r13
	and rbp, QWORD PTR [r9+48]
	xor r15, rbp
	mov rbp, QWORD PTR [r9+48]
	xor rbp, rbx
	mov QWORD PTR [r9+104], r13
	mov r13, rcx
	xor r13, QWORD PTR [r9+64]
	mov QWORD PTR [r9+112], rcx
	mov rcx, QWORD PTR [r9+40]
	and rcx, rbx
	mov QWORD PTR [r9+120], rbx
	mov rbx, r13
	and rbx, rbp
	xor rcx, r15
	xor r15, rbx
	mov rbx, QWORD PTR [r9+32]
	and rbx, r10
	mov QWORD PTR [r9+128], rbp
	mov rbp, QWORD PTR [r9+56]
	and rbp, QWORD PTR [r9+24]
	xor rcx, r11
	xor r15, rbx
	xor r11, rbp
	xor rbx, rax
	mov rbp, r14
	xor rbp, QWORD PTR [r9+8]
	xor rcx, QWORD PTR [r9+16]
	xor r11, rax
	mov rax, QWORD PTR [r9+64]
	and rax, QWORD PTR [r9+8]
	xor r11, rbp
	xor rbx, rax
	mov rax, QWORD PTR [r9+64]
	xor rax, QWORD PTR [r9+24]
	xor rbx, rax
	xor r15, r12
	mov r12, rcx
	xor r12, r15
	mov rax, r11
	and rax, rcx
	mov rbp, r15
	xor rbp, rax
	xor rax, rbx
	and rax, r12
	xor r11, rbx
	xor rax, r15
	xor rcx, rax
	mov r12, rax
	and r12, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], r12
	mov r12, rbp
	xor r12, rax
	and r15, r12
	xor rcx, r15
	and r14, rcx
	xor r15, rbp
	and rbp, r11
	xor rbx, rbp
	mov rbp, rcx
	and rbp, QWORD PTR [r9+88]
	and r15, rbx
	xor r15, r11
	mov r11, rbx
	xor r11, r15
	and r13, r11
	mov r12, rbx
	xor r12, rax
	and r10, r12
	and r11, QWORD PTR [r9+128]
	mov QWORD PTR [r9+128], r14
	mov r14, r15
	and r14, QWORD PTR [r9+104]
	mov QWORD PTR [r9+104], r14
	mov r14, r12
	and r14, QWORD PTR [r9+32]
	xor r14, r13
	mov QWORD PTR [r9+32], r14
	mov r14, r15
	and r14, QWORD PTR [r9+48]
	xor r15, rcx
	xor r12, r15
	xor r13, QWORD PTR [r9+56]
	xor rcx, rax
	and rax, QWORD PTR [r9+24]
	xor r11, r14
	xor r10, r11
	mov QWORD PTR [r9+24], r10
	mov r10, r12
	and r10, QWORD PTR [r9+96]
	xor r11, r10
	xor r11, rax
	xor rbp, rax
	mov rax, rcx
	and rax, QWORD PTR [r9+8]
	and rcx, QWORD PTR [r9+64]
	xor r11, rax
	and r12, QWORD PTR [r9+112]
	mov rax, rbx
	and rax, QWORD PTR [r9+120]
	xor r12, QWORD PTR [r9+104]
	xor r14, rax
	mov rax, r15
	and rax, QWORD PTR [r9+80]
	and rbx, QWORD PTR [r9+40]
	xor rax, r12
	xor r14, rbp
	xor r13, rax
	xor rax, rbx
	xor rax, QWORD PTR [r9]
	and r15, QWORD PTR [r9+72]
	xor r13, rcx
	xor r11, r15
	xor r12, QWORD PTR [r9+32]
	xor r12, r14
	xor r12, QWORD PTR [r9]
	xor r14, rax
	xor r10, rax
	xor r10, QWORD PTR [r9]
	xor rbp, r10
	xor r10, r13
	xor rbx, r12
	xor rbx, QWORD PTR [r9]
	xor rbx, QWORD PTR [r9+128]
	xor r10, QWORD PTR [r9+24]
	xor r10, QWORD PTR [r9]
	xor rbp, r15
	xor rbx, QWORD PTR [r9+104]
	xor rbx, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], rax
	mov rax, r12
	mov QWORD PTR [r9+104], rbx
	mov rbx, QWORD PTR [r9+56]
	mov rcx, r13
	mov QWORD PTR [r9+24], rbp
	mov rbp, r11
	mov QWORD PTR [r9+128], r10
	mov r10, QWORD PTR [r9+104]
	mov r11, r14
	mov r12, QWORD PTR [r9+128]
	mov r13, QWORD PTR [r9+24]
	and rax, 16843009
	and rbx, 16843009
	ror rbx, 63
	xor rax, rbx
	and rcx, 16843009
	ror rcx, 62
	xor rax, rcx
	and rbp, 16843009
	ror rbp, 61
	xor rax, rbp
	and r10, 16843009
	ror r10, 60
	xor rax, r10
	and r11, 16843009
	ror r11, 59
	xor rax, r11
	and r12, 16843009
	ror r12, 58
	xor rax, r12
	and r13, 16843009
	ror r13, 57
	xor rax, r13
25:
	jmp 23f
22:
	mov rbx, rax
	shr rbx, 1
	mov rcx, rax
	shr rcx, 2
	mov rbp, rax
	shr rbp, 3
	mov r10, rax
	shr r10, 4
	mov r11, rax
	shr r11, 5
	mov r12, rax
	shr r12, 6
	mov r13, rax
	shr r13, 7
	mov r14, -1
	mov QWORD PTR [r9], r14
	xor rcx, r11
	mov r14, rcx
	xor r14, rbx
	mov r15, r14
	xor r15, r12
	xor rax, r14
	xor rbp, r15
	xor rbp, r13
	mov QWORD PTR [r9+8], r12
	mov r12, rbp
	xor r12, rcx
	mov QWORD PTR [r9+16], rcx
	mov rcx, r12
	xor rcx, rax
	xor r11, rcx
	mov QWORD PTR [r9+24], r14
	mov r14, rax
	xor r14, r13
	mov QWORD PTR [r9+32], rax
	mov rax, rcx
	xor rax, r10
	mov QWORD PTR [r9+40], r14
	mov r14, rcx
	xor r14, r15
	mov QWORD PTR [r9+48], r14
	mov r14, r11
	xor r14, r13
	mov QWORD PTR [r9+56], r13
	mov r13, rax
	xor r13, r14
	mov QWORD PTR [r9+64], r11
	mov r11, rax
	and r11, rcx
	mov QWORD PTR [r9+72], rcx
	mov rcx, r12
	xor rcx, r10
	xor r10, rbp
	xor rbp, rax
	mov QWORD PTR [r9+80], rax
	mov rax, r14
	and rax, r15
	mov QWORD PTR [r9+88], r15
	mov r15, rcx
	and r15, rbp
	xor rbx, rcx
	xor rax, r15
	mov QWORD PTR [r9+96], rbp
	mov rbp, r13
	and rbp, QWORD PTR [r9+48]
	xor r15, rbp
	mov rbp, QWORD PTR [r9+48]
	xor rbp, rbx
	mov QWORD PTR [r9+104], r13
	mov r13, rcx
	xor r13, QWORD PTR [r9+64]
	mov QWORD PTR [r9+112], rcx
	mov rcx, QWORD PTR [r9+40]
	and rcx, rbx
	mov QWORD PTR [r9+120], rbx
	mov rbx, r13
	and rbx, rbp
	xor rcx, r15
	xor r15, rbx
	mov rbx, QWORD PTR [r9+32]
	and rbx, r10
	mov QWORD PTR [r9+128], rbp
	mov rbp, QWORD PTR [r9+56]
	and rbp, QWORD PTR [r9+24]
	xor rcx, r11
	xor r15, rbx
	xor r11, rbp
	xor rbx, rax
	mov rbp, r14
	xor rbp, QWORD PTR [r9+8]
	xor rcx, QWORD PTR [r9+16]
	xor r11, rax
	mov rax, QWORD PTR [r9+64]
	and rax, QWORD PTR [r9+8]
	xor r11, rbp
	xor rbx, rax
	mov rax, QWORD PTR [r9+64]
	xor rax, QWORD PTR [r9+24]
	xor rbx, rax
	xor r15, r12
	mov r12, rcx
	xor r12, r15
	mov rax, r11
	and rax, rcx
	mov rbp, r15
	xor rbp, rax
	xor rax, rbx
	and rax, r12
	xor r11, rbx
	xor rax, r15
	xor rcx, rax
	mov r12, rax
	and r12, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], r12
	mov r12, rbp
	xor r12, rax
	and r15, r12
	xor rcx, r15
	and r14, rcx
	xor r15, rbp
	and rbp, r11
	xor rbx, rbp
	mov rbp, rcx
	and rbp, QWORD PTR [r9+88]
	and r15, rbx
	xor r15, r11
	mov r11, rbx
	xor r11, r15
	and r13, r11
	mov r12, rbx
	xor r12, rax
	and r10, r12
	and r11, QWORD PTR [r9+128]
	mov QWORD PTR [r9+128], r14
	mov r14, r15
	and r14, QWORD PTR [r9+104]
	mov QWORD PTR [r9+104], r14
	mov r14, r12
	and r14, QWORD PTR [r9+32]
	xor r14, r13
	mov QWORD PTR [r9+32], r14
	mov r14, r15
	and r14, QWORD PTR [r9+48]
	xor r15, rcx
	xor r12, r15
	xor r13, QWORD PTR [r9+56]
	xor rcx, rax
	and rax, QWORD PTR [r9+24]
	xor r11, r14
	xor r10, r11
	mov QWORD PTR [r9+24], r10
	mov r10, r12
	and r10, QWORD PTR [r9+96]
	xor r11, r10
	xor r11, rax
	xor rbp, rax
	mov rax, rcx
	and rax, QWORD PTR [r9+8]
	and rcx, QWORD PTR [r9+64]
	xor r11, rax
	and r12, QWORD PTR [r9+112]
	mov rax, rbx
	and rax, QWORD PTR [r9+120]
	xor r12, QWORD PTR [r9+104]
	xor r14, rax
	mov rax, r15
	and rax, QWORD PTR [r9+80]
	and rbx, QWORD PTR [r9+40]
	xor rax, r12
	xor r14, rbp
	xor r13, rax
	xor rax, rbx
	xor rax, QWORD PTR [r9]
	and r15, QWORD PTR [r9+72]
	xor r13, rcx
	xor r11, r15
	xor r12, QWORD PTR [r9+32]
	xor r12, r14
	xor r12, QWORD PTR [r9]
	xor r14, rax
	xor r10, rax
	xor r10, QWORD PTR [r9]
	xor rbp, r10
	xor r10, r13
	xor rbx, r12
	xor rbx, QWORD PTR [r9]
	xor rbx, QWORD PTR [r9+128]
	xor r10, QWORD PTR [r9+24]
	xor r10, QWORD PTR [r9]
	xor rbp, r15
	xor rbx, QWORD PTR [r9+104]
	xor rbx, QWORD PTR [r9+56]
	mov QWORD PTR [r9+56], rax
	mov rax, r12
	mov QWORD PTR [r9+104], rbx
	mov rbx, QWORD PTR [r9+56]
	mov rcx, r13
	mov QWORD PTR [r9+24], rbp
	mov rbp, r11
	mov QWORD PTR [r9+128], r10
	mov r10, QWORD PTR [r9+104]
	mov r11, r14
	mov r12, QWORD PTR [r9+128]
	mov r13, QWORD PTR [r9+24]
	and rax, 16843009
	and rbx, 16843009
	ror rbx, 63
	xor rax, rbx
	and rcx, 16843009
	ror rcx, 62
	xor rax, rcx
	and rbp, 16843009
	ror rbp, 61
	xor rax, rbp
	and r10, 16843009
	ror r10, 60
	xor rax, r10
	and r11, 16843009
	ror r11, 59
	xor rax, r11
	and r12, 16843009
	ror r12, 58
	xor rax, r12
	and r13, 16843009
	ror r13, 57
	xor rax, r13
	ror eax, 8
	mov r10, QWORD PTR [r9+432]
	xor rax, r10
	shl r10, 1
	mov r11, r10
	shr r11, 8
	xor r12d, r12d
	sub r12, r11
	and r12, 283
	xor r10, r12
	mov QWORD PTR [r9+432], r10
23:
	mov r10, rdx
	sub r10, rsi
	xor eax, DWORD PTR [r10]
	mov DWORD PTR [rdx], eax
	add rdx, 4
	add r8, 4
	cmp r8, rsi
	je 26f
	jmp 27f
26:
	xor r8d, r8d
27:
	sub rdi, 4
	jne 21b
	mov rbx, QWORD PTR [r9+384]
	mov rbp, QWORD PTR [r9+392]
	mov r12, QWORD PTR [r9+400]
	mov r13, QWORD PTR [r9+408]
	mov r14, QWORD PTR [r9+416]
	mov r15, QWORD PTR [r9+424]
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
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+344], xmm0
	movdqu XMMWORD PTR [rsp+360], xmm0
	movdqu XMMWORD PTR [rsp+376], xmm0
	movdqu XMMWORD PTR [rsp+392], xmm0
	movdqu XMMWORD PTR [rsp+408], xmm0
	movdqu XMMWORD PTR [rsp+424], xmm0
	movdqu XMMWORD PTR [rsp+440], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	add rsp, 520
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
	sub rsp, 512
	.cfi_def_cfa_offset 536
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 536
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 512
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
