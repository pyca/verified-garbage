// The functions of `src/internal/vg_aes_gcm_siv_open_body_aesni_pclmul.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_open_body_aesni_pclmul:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 776
	.cfi_def_cfa_offset 784
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+784]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+792]
	mov QWORD PTR [rsp+16], rax
	mov rax, rsp
	add rax, 32
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+24]
	mov r10, QWORD PTR [rsp+8]
	mov QWORD PTR [rax+144], rbx
	mov QWORD PTR [rax+160], r12
	mov QWORD PTR [rax+168], r13
	mov QWORD PTR [rax+176], r14
	mov QWORD PTR [rax+184], r15
	mov r15, rax
	mov r13, rdi
	mov QWORD PTR [r15+200], rsi
	mov QWORD PTR [r15+208], rdx
	mov QWORD PTR [r15+216], rcx
	mov QWORD PTR [r15+224], r8
	mov QWORD PTR [r15+232], r9
	mov QWORD PTR [r15+240], r10
	mov rcx, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [r15+8], rax
	call {vg_aes_gcm_siv_reg_keys}
	movdqu xmm0, XMMWORD PTR [r15]
	movabs rax, -9223372036854775808
	movq xmm9, rax
	pslldq xmm9, 8
	por xmm9, xmm0
	mov eax, 1
	movq xmm10, rax
	mov rdi, r15
	add rdi, 248
	mov rsi, QWORD PTR [r15+200]
	mov r10, rsi
	shl r10, 4
	add r10, rdi
	mov r12, QWORD PTR [r15+232]
	mov r14, QWORD PTR [r15+240]
	mov rbx, r14
	shr rbx, 4
	and r14, 15
	test rbx, rbx
	call {vg_aes_gcm_siv_reg_crypt}
	mov rax, QWORD PTR [r15+16]
	mov rdx, QWORD PTR [r15+24]
	mov rcx, rax
	and rcx, 1
	xor r8d, r8d
	sub r8, rcx
	shr rax, 1
	mov rcx, rdx
	and rcx, 1
	ror rcx, 1
	or rax, rcx
	shr rdx, 1
	movabs rcx, -2233785415175766016
	and rcx, r8
	xor rdx, rcx
	movq xmm7, rax
	movq xmm11, rdx
	punpcklqdq xmm7, xmm11
	mov rax, 0
	movq xmm1, rax
	movabs rax, -4467570830351532032
	movq xmm12, rax
	punpcklqdq xmm1, xmm12
	mov rax, 1
	movq xmm13, rax
	movabs rax, -4467570830351532032
	movq xmm12, rax
	punpcklqdq xmm13, xmm12
	mov rax, -1
	movq xmm14, rax
	punpcklqdq xmm14, xmm14
	movdqa xmm3, xmm7
	psllq xmm3, 1
	movdqa xmm11, xmm7
	psrlq xmm11, 63
	pslldq xmm11, 8
	por xmm3, xmm11
	pshufd xmm11, xmm7, 255
	psrld xmm11, 31
	paddd xmm11, xmm14
	pandn xmm11, xmm13
	pxor xmm3, xmm11
	pxor xmm2, xmm2
	mov r12, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	call {vg_aes_gcm_siv_reg_absorb_aad}
	mov r12, QWORD PTR [r15+232]
	mov r14, QWORD PTR [r15+240]
	call {vg_aes_gcm_siv_reg_absorb}
	mov rax, QWORD PTR [r15+224]
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, QWORD PTR [r15+240]
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	movq xmm7, rax
	movq xmm11, rdx
	punpcklqdq xmm7, xmm11
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm7, xmm2
	movdqa xmm11, xmm7
	pclmulqdq xmm11, xmm3, 0
	pxor xmm8, xmm11
	movdqa xmm11, xmm7
	pclmulqdq xmm11, xmm3, 17
	pxor xmm10, xmm11
	movdqa xmm11, xmm7
	pclmulqdq xmm11, xmm3, 1
	pxor xmm9, xmm11
	movdqa xmm11, xmm7
	pclmulqdq xmm11, xmm3, 16
	pxor xmm9, xmm11
	movdqa xmm11, xmm9
	psrldq xmm11, 8
	pxor xmm10, xmm11
	pslldq xmm9, 8
	pxor xmm8, xmm9
	movdqa xmm11, xmm8
	pclmulqdq xmm11, xmm1, 16
	pshufd xmm8, xmm8, 78
	pxor xmm8, xmm11
	movdqa xmm11, xmm8
	pclmulqdq xmm11, xmm1, 16
	pshufd xmm8, xmm8, 78
	pxor xmm8, xmm11
	movdqa xmm2, xmm10
	pxor xmm2, xmm8
	call {vg_aes_gcm_siv_reg_tag_check}
	mov rax, QWORD PTR [r15]
	xor rax, QWORD PTR [r15+128]
	mov rdx, QWORD PTR [r15+8]
	xor rdx, QWORD PTR [r15+136]
	or rax, rdx
	cmp rax, 1
	mov eax, 0
	adc eax, 0
	mov QWORD PTR [r15+192], rax
	mov rax, QWORD PTR [r15+192]
	test rax, rax
	je 20f
21:
	mov rax, QWORD PTR [r15+192]
	mov rbx, QWORD PTR [r15+144]
	mov r12, QWORD PTR [r15+160]
	mov r13, QWORD PTR [r15+168]
	mov r14, QWORD PTR [r15+176]
	mov r15, QWORD PTR [r15+184]
	add rsp, 776
	.cfi_def_cfa_offset 8
	ret
20:
	.cfi_def_cfa rsp, 784
	.cfi_restore rbp
	mov r12, QWORD PTR [r15+232]
	mov r14, QWORD PTR [r15+240]
	xor r11d, r11d
	sub r11, QWORD PTR [r15+192]
	xor r10d, r10d
	mov rcx, r14
	shr rcx, 4
	test rcx, rcx
	je 22f
	movq xmm0, r11
	punpcklqdq xmm0, xmm0
23:
	movdqu xmm1, XMMWORD PTR [r12+r10*1]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [r12+r10*1], xmm1
	add r10, 16
	sub rcx, 1
	jne 23b
22:
	cmp r10, r14
	je 24f
25:
	movzx eax, BYTE PTR [r12+r10*1]
	and rax, r11
	mov BYTE PTR [r12+r10*1], al
	add r10, 1
	cmp r10, r14
	jne 25b
24:
	jmp 21b
	.cfi_endproc
	.p2align 6
