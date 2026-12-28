// The functions of `src/internal/vg_p384_select.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_select:
	mov rax, QWORD PTR [rdi+r8*1]
	mov rdx, QWORD PTR [rdi+r11*1]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1], rax
	mov rax, QWORD PTR [rdi+r8*1+8]
	mov rdx, QWORD PTR [rdi+r11*1+8]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+8], rax
	mov rax, QWORD PTR [rdi+r8*1+16]
	mov rdx, QWORD PTR [rdi+r11*1+16]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+16], rax
	mov rax, QWORD PTR [rdi+r8*1+24]
	mov rdx, QWORD PTR [rdi+r11*1+24]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+24], rax
	mov rax, QWORD PTR [rdi+r8*1+32]
	mov rdx, QWORD PTR [rdi+r11*1+32]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+32], rax
	mov rax, QWORD PTR [rdi+r8*1+40]
	mov rdx, QWORD PTR [rdi+r11*1+40]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+r9*1+40], rax
	ret
	.p2align 6
