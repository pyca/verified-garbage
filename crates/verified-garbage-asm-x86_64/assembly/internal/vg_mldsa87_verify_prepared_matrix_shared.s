// The functions of `src/internal/vg_mldsa87_verify_prepared_matrix_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_prepared_matrix_shared:
	mov r8, QWORD PTR [rdi+2592]
	test r8, r8
	jne 20f
	mov eax, 0
	jmp 21f
20:
	call {vg_mldsa87_verify_with_cache_shared}
21:
	ret
	.p2align 6
