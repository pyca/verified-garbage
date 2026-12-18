// The functions of `src/internal/vg_mldsa_mask.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_mask:
	.cfi_startproc
	xor edx, edx
	sub edx, eax
	movq xmm0, rdx
	pshufd xmm0, xmm0, 0
20:
	movdqu xmm1, XMMWORD PTR [rdi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [rdi], xmm1
	add rdi, 16
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
