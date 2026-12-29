// The functions of `src/internal/vg_secp256k1_copy.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_copy:
	mov rax, QWORD PTR [rdi+r15*1]
	mov QWORD PTR [rdi+r14*1], rax
	mov rax, QWORD PTR [rdi+r15*1+8]
	mov QWORD PTR [rdi+r14*1+8], rax
	mov rax, QWORD PTR [rdi+r15*1+16]
	mov QWORD PTR [rdi+r14*1+16], rax
	mov rax, QWORD PTR [rdi+r15*1+24]
	mov QWORD PTR [rdi+r14*1+24], rax
	ret
	.p2align 6
