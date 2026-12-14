// The functions of `src/internal/vg_mldsa_dot8.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_dot8:
	.cfi_startproc
	mov eax, 8380417
	movq xmm15, rax
	pshufd xmm15, xmm15, 0
	mov eax, -58728449
	movq xmm14, rax
	pshufd xmm14, xmm14, 0
	mov eax, 2365951
	movq xmm11, rax
	pshufd xmm11, xmm11, 0
	mov r8, rdi
	mov r10, rsi
	mov ecx, 64
20:
	movdqu xmm0, XMMWORD PTR [r10]
	movdqu xmm1, XMMWORD PTR [rdx]
	pshufd xmm6, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm6, xmm3
	pmuludq xmm0, xmm1
	movdqa xmm5, xmm0
	movdqu xmm0, XMMWORD PTR [r10+1024]
	movdqu xmm1, XMMWORD PTR [rdx+1024]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [r10+2048]
	movdqu xmm1, XMMWORD PTR [rdx+2048]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [r10+3072]
	movdqu xmm1, XMMWORD PTR [rdx+3072]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [r10+4096]
	movdqu xmm1, XMMWORD PTR [rdx+4096]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [r10+5120]
	movdqu xmm1, XMMWORD PTR [rdx+5120]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [r10+6144]
	movdqu xmm1, XMMWORD PTR [rdx+6144]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqu xmm0, XMMWORD PTR [r10+7168]
	movdqu xmm1, XMMWORD PTR [rdx+7168]
	pshufd xmm2, xmm0, 245
	pshufd xmm3, xmm1, 245
	pmuludq xmm2, xmm3
	pmuludq xmm0, xmm1
	paddq xmm5, xmm0
	paddq xmm6, xmm2
	movdqa xmm2, xmm5
	pmuludq xmm2, xmm14
	pmuludq xmm2, xmm15
	paddq xmm5, xmm2
	psrlq xmm5, 32
	movdqa xmm2, xmm6
	pmuludq xmm2, xmm14
	pmuludq xmm2, xmm15
	paddq xmm6, xmm2
	por xmm5, xmm6
	pshufd xmm4, xmm5, 245
	pmuludq xmm5, xmm11
	pmuludq xmm4, xmm11
	movdqa xmm2, xmm5
	pmuludq xmm2, xmm14
	pmuludq xmm2, xmm15
	paddq xmm5, xmm2
	psrlq xmm5, 32
	movdqa xmm2, xmm4
	pmuludq xmm2, xmm14
	pmuludq xmm2, xmm15
	paddq xmm4, xmm2
	por xmm5, xmm4
	psubd xmm5, xmm15
	movdqa xmm2, xmm5
	psrad xmm2, 31
	pand xmm2, xmm15
	paddd xmm5, xmm2
	movdqu XMMWORD PTR [r8], xmm5
	add r8, 16
	add r10, 16
	add rdx, 16
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
