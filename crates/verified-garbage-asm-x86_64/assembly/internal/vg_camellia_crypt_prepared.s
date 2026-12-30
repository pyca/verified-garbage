// The functions of `src/internal/vg_camellia_crypt_prepared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_crypt_prepared:
	mov r9, rsi
	mov QWORD PTR [r9+2968], rbx
	mov QWORD PTR [r9+2976], r12
	mov QWORD PTR [r9+2984], r13
	mov QWORD PTR [r9+2992], r14
	mov QWORD PTR [r9+3000], r15
	cmp rdi, 18
	je 20f
	mov rdi, r9
	add rdi, 2816
	jmp 21f
20:
	mov rdi, r9
	add rdi, 2304
21:
	mov QWORD PTR [r9+2944], rdi
	mov rdx, r9
	add rdx, 3016
	call {vg_camellia_crypt8}
	mov rbx, QWORD PTR [r9+2968]
	mov r12, QWORD PTR [r9+2976]
	mov r13, QWORD PTR [r9+2984]
	mov r14, QWORD PTR [r9+2992]
	mov r15, QWORD PTR [r9+3000]
	ret
	.p2align 6
