// The functions of `src/internal/vg_zeroize_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_zeroize_core:
	.cfi_startproc
	mov rax, 0
	mov rdx, rsi
	shr rdx, 5
	cmp rdx, 0
	je 20f
21:
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+8], rax
	mov QWORD PTR [rdi+16], rax
	mov QWORD PTR [rdi+24], rax
	add rdi, 32
	sub rdx, 1
	jne 21b
20:
	mov rdx, rsi
	shr rdx, 3
	and rdx, 3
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
	ret
	.cfi_endproc
	.p2align 6
