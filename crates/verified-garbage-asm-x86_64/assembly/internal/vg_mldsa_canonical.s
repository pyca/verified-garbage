// The functions of `src/internal/vg_mldsa_canonical.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_canonical:
	.cfi_startproc
	mov ecx, 8380417
	movq xmm2, rcx
	pshufd xmm2, xmm2, 0
	mov ecx, 92184587
	movq xmm3, rcx
	pshufd xmm3, xmm3, 0
	mov ecx, 64
20:
	movdqu xmm0, XMMWORD PTR [rdi]
	paddd xmm0, xmm3
	movdqa xmm1, xmm0
	psrld xmm1, 23
	pslld xmm0, 9
	psrld xmm0, 9
	psubd xmm0, xmm1
	pslld xmm1, 13
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm2
	paddd xmm0, xmm1
	movdqu XMMWORD PTR [rdi], xmm0
	add rdi, 16
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
