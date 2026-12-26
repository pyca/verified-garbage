// The functions of `src/internal/vg_aes_gcm_siv_reg_keys.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_reg_keys:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r13
	.cfi_undefined r15
	mov rdi, r13
	mov rsi, QWORD PTR [r15+200]
	mov r10, rsi
	shl r10, 4
	add r10, rdi
	mov rdx, QWORD PTR [r15+208]
	xor ebx, ebx
20:
	mov rax, QWORD PTR [rdx+4]
	movq xmm2, rax
	mov eax, DWORD PTR [rdx]
	shl rax, 32
	or rax, rbx
	movq xmm0, rax
	punpcklqdq xmm0, xmm2
	or rax, 1
	movq xmm1, rax
	punpcklqdq xmm1, xmm2
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	pxor xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	cmp rsi, 10
	je 21f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	cmp rsi, 12
	je 22f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
	aesenc xmm1, xmm8
22:
21:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	aesenclast xmm1, xmm8
	punpcklqdq xmm0, xmm1
	mov rax, rbx
	shl rax, 3
	add rax, r15
	movdqu XMMWORD PTR [rax+16], xmm0
	add rbx, 2
	mov rax, rsi
	shr rax, 1
	sub rax, 1
	cmp rbx, rax
	jne 20b
	mov rdi, r15
	add rdi, 32
	mov rsi, QWORD PTR [r15+200]
	sub rsi, 6
	add rsi, rsi
	add rsi, rsi
	mov rdx, r15
	add rdx, 248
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
	je 23f
	cmp rsi, 32
	je 25f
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
	jmp 26f
25:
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
26:
	jmp 24f
23:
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
24:
	ret
	.cfi_endproc
	.p2align 6
