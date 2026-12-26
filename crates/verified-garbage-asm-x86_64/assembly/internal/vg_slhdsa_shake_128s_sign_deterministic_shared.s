// The functions of `src/internal/vg_slhdsa_shake_128s_sign_deterministic_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_128s_sign_deterministic_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 16
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp], r9
	mov r9, rdi
	add r9, 32
	call {vg_slhdsa_shake_128s_sign_body_s48}
	add rsp, 16
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
