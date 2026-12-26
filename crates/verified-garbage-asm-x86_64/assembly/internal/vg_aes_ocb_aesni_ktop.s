// The functions of `src/internal/vg_aes_ocb_aesni_ktop.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_aesni_ktop:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r15
	mov rsi, QWORD PTR [r15+232]
	mov r10, rsi
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, rdi
	xor rax, rax
	mov QWORD PTR [r15+112], rax
	mov QWORD PTR [r15+120], rax
	mov rbx, QWORD PTR [r15+288]
	mov r12, QWORD PTR [r15+296]
	mov rsi, r15
	add rsi, 128
	sub rsi, r12
	xor ecx, ecx
20:
	movzx eax, BYTE PTR [rbx+rcx*1]
	mov BYTE PTR [rsi+rcx*1], al
	add rcx, 1
	cmp rcx, r12
	jne 20b
	mov rax, 1
	mov BYTE PTR [rsi-1], al
	mov rax, QWORD PTR [r15+224]
	and rax, 15
	add rax, rax
	add rax, rax
	add rax, rax
	add rax, rax
	movzx ecx, BYTE PTR [r15+112]
	or rcx, rax
	mov BYTE PTR [r15+112], cl
	movzx eax, BYTE PTR [r15+127]
	mov rcx, rax
	and rcx, 63
	mov QWORD PTR [r15+256], rcx
	and rax, 192
	mov BYTE PTR [r15+127], al
	mov rsi, r10
	sub rsi, rdi
	shr rsi, 4
	movdqu xmm0, XMMWORD PTR [r15+112]
	movdqu xmm8, XMMWORD PTR [rdi]
	pxor xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+16]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+32]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+48]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+64]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+80]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+96]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+112]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+128]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+144]
	aesenc xmm0, xmm8
	cmp rsi, 10
	je 21f
	movdqu xmm8, XMMWORD PTR [rdi+160]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+176]
	aesenc xmm0, xmm8
	cmp rsi, 12
	je 22f
	movdqu xmm8, XMMWORD PTR [rdi+192]
	aesenc xmm0, xmm8
	movdqu xmm8, XMMWORD PTR [rdi+208]
	aesenc xmm0, xmm8
22:
21:
	movdqu xmm8, XMMWORD PTR [r10]
	aesenclast xmm0, xmm8
	movdqu XMMWORD PTR [r15+112], xmm0
	ret
	.cfi_endproc
	.p2align 6
