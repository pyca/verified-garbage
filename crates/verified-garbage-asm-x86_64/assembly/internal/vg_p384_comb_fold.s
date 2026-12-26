// The functions of `src/internal/vg_p384_comb_fold.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_fold:
	.cfi_startproc
	movdqa xmm12, xmm0
	punpckhqdq xmm12, xmm12
	por xmm0, xmm12
	movdqa xmm12, xmm1
	punpckhqdq xmm12, xmm12
	por xmm1, xmm12
	movdqa xmm12, xmm2
	punpckhqdq xmm12, xmm12
	por xmm2, xmm12
	movdqa xmm12, xmm3
	punpckhqdq xmm12, xmm12
	por xmm3, xmm12
	movdqa xmm12, xmm4
	punpckhqdq xmm12, xmm12
	por xmm4, xmm12
	movdqa xmm12, xmm5
	punpckhqdq xmm12, xmm12
	por xmm5, xmm12
	movdqa xmm12, xmm6
	punpckhqdq xmm12, xmm12
	por xmm6, xmm12
	movdqa xmm12, xmm7
	punpckhqdq xmm12, xmm12
	por xmm7, xmm12
	movdqa xmm12, xmm8
	punpckhqdq xmm12, xmm12
	por xmm8, xmm12
	movdqa xmm12, xmm9
	punpckhqdq xmm12, xmm12
	por xmm9, xmm12
	movdqa xmm12, xmm11
	punpckhqdq xmm12, xmm12
	por xmm11, xmm12
	movdqa xmm12, xmm14
	punpckhqdq xmm12, xmm12
	por xmm14, xmm12
	punpcklqdq xmm0, xmm1
	movdqu XMMWORD PTR [rdi+1024], xmm0
	punpcklqdq xmm2, xmm3
	movdqu XMMWORD PTR [rdi+1040], xmm2
	punpcklqdq xmm4, xmm5
	movdqu XMMWORD PTR [rdi+1056], xmm4
	punpcklqdq xmm6, xmm7
	movdqu XMMWORD PTR [rdi+1072], xmm6
	punpcklqdq xmm8, xmm9
	movdqu XMMWORD PTR [rdi+1088], xmm8
	punpcklqdq xmm11, xmm14
	movdqu XMMWORD PTR [rdi+1104], xmm11
	ret
	.cfi_endproc
	.p2align 6
