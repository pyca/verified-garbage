// The functions of `src/internal/vg_mldsa_expand_mask_poly4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_expand_mask_poly4_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	mov QWORD PTR [rcx+5088], rbx
	mov QWORD PTR [rcx+5096], rbp
	mov QWORD PTR [rcx+5104], r12
	mov QWORD PTR [rcx+5112], r13
	mov QWORD PTR [rcx+5120], r14
	mov rbx, rcx
	mov r12, rdi
	mov r13, rdx
	mov r14, rsi
	mov rdi, r12
	mov rsi, rbx
	add rsi, 2368
	mov rdx, rbx
	call {vg_shake256_66x4_avx512}
	mov rdi, rbx
	add rdi, 2368
	mov rcx, r14
	mov r8, r13
	add r8, 0
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 3048
	mov rcx, r14
	mov r8, r13
	add r8, 1024
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 3728
	mov rcx, r14
	mov r8, r13
	add r8, 2048
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 4408
	mov rcx, r14
	mov r8, r13
	add r8, 3072
	call {vg_mldsa_bit_unpack_avx2}
	mov r14, QWORD PTR [rbx+5120]
	mov r13, QWORD PTR [rbx+5112]
	mov r12, QWORD PTR [rbx+5104]
	mov rbp, QWORD PTR [rbx+5096]
	mov rbx, QWORD PTR [rbx+5088]
	ret
	.cfi_endproc
	.p2align 6
