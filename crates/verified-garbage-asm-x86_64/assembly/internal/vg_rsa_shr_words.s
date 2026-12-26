// The functions of `src/internal/vg_rsa_shr_words.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_shr_words:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r14
	xor r14d, r14d
20:
	mov rax, QWORD PTR [r8+r14*8]
	shr rax, cl
	mov rdx, QWORD PTR [r8+r14*8+8]
	shl rdx, 1
	xor rcx, 63
	shl rdx, cl
	xor rcx, 63
	add rax, rdx
	mov QWORD PTR [rsi+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
