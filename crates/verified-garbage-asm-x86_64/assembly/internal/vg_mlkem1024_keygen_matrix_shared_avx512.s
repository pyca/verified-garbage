// The functions of `src/internal/vg_mlkem1024_keygen_matrix_shared_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_keygen_matrix_shared_avx512:
	sub rsp, 16
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+8], rcx
	call {vg_mlkem1024_keygen_matrix_body_avx512}
	mov QWORD PTR [rsp], rax
	mov rdi, QWORD PTR [rsp+8]
	mov esi, 24576
	call {vg_zeroize_avx_core}
	mov rax, QWORD PTR [rsp]
	add rsp, 16
	ret
	.p2align 6
