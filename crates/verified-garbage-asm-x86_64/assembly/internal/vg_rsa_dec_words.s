// The functions of `src/internal/vg_rsa_dec_words.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_dec_words:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r14
	.cfi_undefined r15
	xor r14d, r14d
20:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, 0
	mov QWORD PTR [rbx+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
