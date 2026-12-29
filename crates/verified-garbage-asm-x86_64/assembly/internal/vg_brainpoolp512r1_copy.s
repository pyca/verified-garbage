// The functions of `src/internal/vg_brainpoolp512r1_copy.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_copy:
	mov rax, QWORD PTR [rdi+rdx*1]
	mov QWORD PTR [rdi+rsi*1], rax
	mov rax, QWORD PTR [rdi+rdx*1+8]
	mov QWORD PTR [rdi+rsi*1+8], rax
	mov rax, QWORD PTR [rdi+rdx*1+16]
	mov QWORD PTR [rdi+rsi*1+16], rax
	mov rax, QWORD PTR [rdi+rdx*1+24]
	mov QWORD PTR [rdi+rsi*1+24], rax
	mov rax, QWORD PTR [rdi+rdx*1+32]
	mov QWORD PTR [rdi+rsi*1+32], rax
	mov rax, QWORD PTR [rdi+rdx*1+40]
	mov QWORD PTR [rdi+rsi*1+40], rax
	mov rax, QWORD PTR [rdi+rdx*1+48]
	mov QWORD PTR [rdi+rsi*1+48], rax
	mov rax, QWORD PTR [rdi+rdx*1+56]
	mov QWORD PTR [rdi+rsi*1+56], rax
	ret
	.p2align 6
