// The functions of `src/internal/vg_mldsa65_sign_message_prepared_deterministic_matrix_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_message_prepared_deterministic_matrix_body_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 24
	.cfi_def_cfa_offset 32
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+32]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp], r9
	lea r9, {VG_MLDSA_ZERO_RND}
	call {vg_mldsa65_sign_message_prepared_matrix_core_avx512}
	add rsp, 24
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
