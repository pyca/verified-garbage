// The functions of `src/internal/vg_p521_select.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_select:
	mov rax, QWORD PTR [rdi+rsi*1]
	mov rdx, QWORD PTR [rdi+r8*1]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1], rax
	mov rax, QWORD PTR [rdi+rsi*1+8]
	mov rdx, QWORD PTR [rdi+r8*1+8]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+8], rax
	mov rax, QWORD PTR [rdi+rsi*1+16]
	mov rdx, QWORD PTR [rdi+r8*1+16]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+16], rax
	mov rax, QWORD PTR [rdi+rsi*1+24]
	mov rdx, QWORD PTR [rdi+r8*1+24]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+24], rax
	mov rax, QWORD PTR [rdi+rsi*1+32]
	mov rdx, QWORD PTR [rdi+r8*1+32]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+32], rax
	mov rax, QWORD PTR [rdi+rsi*1+40]
	mov rdx, QWORD PTR [rdi+r8*1+40]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+40], rax
	mov rax, QWORD PTR [rdi+rsi*1+48]
	mov rdx, QWORD PTR [rdi+r8*1+48]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+48], rax
	mov rax, QWORD PTR [rdi+rsi*1+56]
	mov rdx, QWORD PTR [rdi+r8*1+56]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+56], rax
	mov rax, QWORD PTR [rdi+rsi*1+64]
	mov rdx, QWORD PTR [rdi+r8*1+64]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+64], rax
	ret
	.p2align 6
