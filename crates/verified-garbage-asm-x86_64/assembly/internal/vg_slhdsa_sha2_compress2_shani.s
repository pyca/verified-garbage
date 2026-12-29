// The functions of `src/internal/vg_slhdsa_sha2_compress2_shani.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_compress2_shani:
	lea rax, {VG_SHA256_SHANI_K}
	movdqu xmm8, XMMWORD PTR [rax+256]
20:
	movdqu xmm1, XMMWORD PTR [rdi]
	movdqu xmm2, XMMWORD PTR [rdi+16]
	pshufd xmm1, xmm1, 177
	pshufd xmm2, xmm2, 177
	movdqa xmm7, xmm2
	punpcklqdq xmm7, xmm1
	punpckhqdq xmm2, xmm1
	movdqa xmm1, xmm7
	movdqu xmm9, XMMWORD PTR [rdi+32]
	movdqu xmm10, XMMWORD PTR [rdi+48]
	pshufd xmm9, xmm9, 177
	pshufd xmm10, xmm10, 177
	movdqa xmm7, xmm10
	punpcklqdq xmm7, xmm9
	punpckhqdq xmm10, xmm9
	movdqa xmm9, xmm7
	mov ecx, 0
	movdqu xmm3, XMMWORD PTR [rsi]
	pshufb xmm3, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1]
	paddd xmm0, xmm3
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	movdqu xmm11, XMMWORD PTR [rsi+640]
	pshufb xmm11, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1]
	paddd xmm0, xmm11
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	movdqu xmm4, XMMWORD PTR [rsi+16]
	pshufb xmm4, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+16]
	paddd xmm0, xmm4
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	movdqu xmm12, XMMWORD PTR [rsi+656]
	pshufb xmm12, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+16]
	paddd xmm0, xmm12
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	movdqu xmm5, XMMWORD PTR [rsi+32]
	pshufb xmm5, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+32]
	paddd xmm0, xmm5
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	movdqu xmm13, XMMWORD PTR [rsi+672]
	pshufb xmm13, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+32]
	paddd xmm0, xmm13
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	movdqu xmm6, XMMWORD PTR [rsi+48]
	pshufb xmm6, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+48]
	paddd xmm0, xmm6
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	movdqu xmm14, XMMWORD PTR [rsi+688]
	pshufb xmm14, xmm8
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+48]
	paddd xmm0, xmm14
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	mov ecx, 64
21:
	sha256msg1 xmm3, xmm4
	movdqa xmm7, xmm6
	palignr xmm7, xmm5, 4
	paddd xmm3, xmm7
	sha256msg2 xmm3, xmm6
	movdqu xmm0, XMMWORD PTR [rax+rcx*1]
	paddd xmm0, xmm3
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	sha256msg1 xmm11, xmm12
	movdqa xmm7, xmm14
	palignr xmm7, xmm13, 4
	paddd xmm11, xmm7
	sha256msg2 xmm11, xmm14
	movdqu xmm0, XMMWORD PTR [rax+rcx*1]
	paddd xmm0, xmm11
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	sha256msg1 xmm4, xmm5
	movdqa xmm7, xmm3
	palignr xmm7, xmm6, 4
	paddd xmm4, xmm7
	sha256msg2 xmm4, xmm3
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+16]
	paddd xmm0, xmm4
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	sha256msg1 xmm12, xmm13
	movdqa xmm7, xmm11
	palignr xmm7, xmm14, 4
	paddd xmm12, xmm7
	sha256msg2 xmm12, xmm11
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+16]
	paddd xmm0, xmm12
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	sha256msg1 xmm5, xmm6
	movdqa xmm7, xmm4
	palignr xmm7, xmm3, 4
	paddd xmm5, xmm7
	sha256msg2 xmm5, xmm4
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+32]
	paddd xmm0, xmm5
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	sha256msg1 xmm13, xmm14
	movdqa xmm7, xmm12
	palignr xmm7, xmm11, 4
	paddd xmm13, xmm7
	sha256msg2 xmm13, xmm12
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+32]
	paddd xmm0, xmm13
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	sha256msg1 xmm6, xmm3
	movdqa xmm7, xmm5
	palignr xmm7, xmm4, 4
	paddd xmm6, xmm7
	sha256msg2 xmm6, xmm5
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+48]
	paddd xmm0, xmm6
	sha256rnds2 xmm2, xmm1, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm1, xmm2, xmm0
	sha256msg1 xmm14, xmm11
	movdqa xmm7, xmm13
	palignr xmm7, xmm12, 4
	paddd xmm14, xmm7
	sha256msg2 xmm14, xmm13
	movdqu xmm0, XMMWORD PTR [rax+rcx*1+48]
	paddd xmm0, xmm14
	sha256rnds2 xmm10, xmm9, xmm0
	pshufd xmm0, xmm0, 14
	sha256rnds2 xmm9, xmm10, xmm0
	add rcx, 64
	cmp rcx, 256
	jne 21b
	movdqa xmm7, xmm1
	punpckhqdq xmm7, xmm2
	punpcklqdq xmm1, xmm2
	pshufd xmm7, xmm7, 177
	pshufd xmm1, xmm1, 177
	movdqu xmm0, XMMWORD PTR [rdi]
	paddd xmm7, xmm0
	movdqu xmm0, XMMWORD PTR [rdi+16]
	paddd xmm1, xmm0
	movdqu XMMWORD PTR [rdi], xmm7
	movdqu XMMWORD PTR [rdi+16], xmm1
	movdqa xmm7, xmm9
	punpckhqdq xmm7, xmm10
	punpcklqdq xmm9, xmm10
	pshufd xmm7, xmm7, 177
	pshufd xmm9, xmm9, 177
	movdqu xmm0, XMMWORD PTR [rdi+32]
	paddd xmm7, xmm0
	movdqu xmm0, XMMWORD PTR [rdi+48]
	paddd xmm9, xmm0
	movdqu XMMWORD PTR [rdi+32], xmm7
	movdqu XMMWORD PTR [rdi+48], xmm9
	add rsi, 64
	sub rdx, 1
	jne 20b
	ret
	.p2align 6
