// The functions of `src/internal/vg_zeroize_avx_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_zeroize_avx_core:
	.cfi_startproc
	vpxor xmm0, xmm0, xmm0
	mov rax, 0
	mov rdx, rsi
	shr rdx, 6
	cmp rdx, 0
	je 20f
21:
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+32], ymm0
	add rdi, 64
	sub rdx, 1
	jne 21b
20:
	mov rdx, rsi
	shr rdx, 3
	and rdx, 7
	cmp rdx, 0
	je 22f
23:
	mov QWORD PTR [rdi], rax
	add rdi, 8
	sub rdx, 1
	jne 23b
22:
	mov rdx, rsi
	and rdx, 7
	cmp rdx, 0
	je 24f
25:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub rdx, 1
	jne 25b
24:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
