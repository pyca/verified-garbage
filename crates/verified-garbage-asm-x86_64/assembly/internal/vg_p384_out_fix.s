// The functions of `src/internal/vg_p384_out_fix.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_out_fix:
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+784]
	mov QWORD PTR [rdi+784], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+792]
	mov QWORD PTR [rdi+792], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+800]
	mov QWORD PTR [rdi+800], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+808]
	mov QWORD PTR [rdi+808], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+816]
	mov QWORD PTR [rdi+816], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+824]
	mov QWORD PTR [rdi+824], rax
	ret
	.p2align 6
