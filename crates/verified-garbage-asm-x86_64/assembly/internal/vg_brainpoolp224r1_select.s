// The functions of `src/internal/vg_brainpoolp224r1_select.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_select:
	mov rax, QWORD PTR [rdi+r14*1]
	mov rdx, QWORD PTR [rdi+r15*1]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r13*1], rax
	mov rax, QWORD PTR [rdi+r14*1+8]
	mov rdx, QWORD PTR [rdi+r15*1+8]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r13*1+8], rax
	mov rax, QWORD PTR [rdi+r14*1+16]
	mov rdx, QWORD PTR [rdi+r15*1+16]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r13*1+16], rax
	mov rax, QWORD PTR [rdi+r14*1+24]
	mov rdx, QWORD PTR [rdi+r15*1+24]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r13*1+24], rax
	ret
	.p2align 6
