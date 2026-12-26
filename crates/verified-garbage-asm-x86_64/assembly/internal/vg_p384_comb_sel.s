// The functions of `src/internal/vg_p384_comb_sel.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_sel:
	.cfi_startproc
	mov ecx, 16
20:
	mov rax, QWORD PTR [rdi+2000]
	movdqu xmm13, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm15
	movdqu xmm12, XMMWORD PTR [rax]
	pand xmm12, xmm13
	por xmm0, xmm12
	movdqu xmm12, XMMWORD PTR [rax+256]
	pand xmm12, xmm13
	por xmm1, xmm12
	movdqu xmm12, XMMWORD PTR [rax+512]
	pand xmm12, xmm13
	por xmm2, xmm12
	movdqu xmm12, XMMWORD PTR [rax+768]
	pand xmm12, xmm13
	por xmm3, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1024]
	pand xmm12, xmm13
	por xmm4, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1280]
	pand xmm12, xmm13
	por xmm5, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1536]
	pand xmm12, xmm13
	por xmm6, xmm12
	movdqu xmm12, XMMWORD PTR [rax+1792]
	pand xmm12, xmm13
	por xmm7, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2048]
	pand xmm12, xmm13
	por xmm8, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2304]
	pand xmm12, xmm13
	por xmm9, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2560]
	pand xmm12, xmm13
	por xmm11, xmm12
	movdqu xmm12, XMMWORD PTR [rax+2816]
	pand xmm12, xmm13
	por xmm14, xmm12
	movdqu xmm12, XMMWORD PTR [rdi+2008]
	pcmpeqd xmm13, xmm13
	psrld xmm13, 31
	pslld xmm13, 1
	paddd xmm12, xmm13
	movdqu XMMWORD PTR [rdi+2008], xmm12
	add rax, 16
	mov QWORD PTR [rdi+2000], rax
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
