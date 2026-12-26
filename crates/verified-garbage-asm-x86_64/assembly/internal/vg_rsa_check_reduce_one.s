// The functions of `src/internal/vg_rsa_check_reduce_one.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_reduce_one:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_rsa_copy_words}
	mov rbx, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+96]
	mov r8, QWORD PTR [rdi+72]
	mov rsi, QWORD PTR [rdi+104]
	mov r9, QWORD PTR [rdi+80]
	call {vg_rsa_check_reduce}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov r10, QWORD PTR [rdi+120]
	xor r15d, r15d
	call {vg_rsa_xor_words}
	cmp r15, 1
	sbb r15, r15
	and r15, QWORD PTR [rdi+176]
	mov QWORD PTR [rdi+176], r15
	ret
	.cfi_endproc
	.p2align 6
