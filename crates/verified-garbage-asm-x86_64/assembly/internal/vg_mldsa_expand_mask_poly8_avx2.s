// The functions of `src/internal/vg_mldsa_expand_mask_poly8_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_expand_mask_poly8_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	mov QWORD PTR [rcx+7808], rbx
	mov QWORD PTR [rcx+7816], r12
	mov QWORD PTR [rcx+7824], r13
	mov QWORD PTR [rcx+7832], r14
	mov rbx, rcx
	mov r12, rdi
	mov r13, rdx
	mov r14, rsi
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 0
	mov rdx, rbx
	add rdx, 5440
	call {vg_shake256_66x4_avx2}
	mov rdi, r12
	add rdi, 264
	mov rsi, rbx
	add rsi, 2720
	mov rdx, rbx
	add rdx, 5440
	call {vg_shake256_66x4_avx2}
	mov rdi, rbx
	add rdi, 0
	mov rcx, r14
	mov r8, r13
	add r8, 0
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 680
	mov rcx, r14
	mov r8, r13
	add r8, 1024
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 1360
	mov rcx, r14
	mov r8, r13
	add r8, 2048
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 2040
	mov rcx, r14
	mov r8, r13
	add r8, 3072
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 2720
	mov rcx, r14
	mov r8, r13
	add r8, 4096
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 3400
	mov rcx, r14
	mov r8, r13
	add r8, 5120
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 4080
	mov rcx, r14
	mov r8, r13
	add r8, 6144
	call {vg_mldsa_bit_unpack_avx2}
	mov rdi, rbx
	add rdi, 4760
	mov rcx, r14
	mov r8, r13
	add r8, 7168
	call {vg_mldsa_bit_unpack_avx2}
	mov rdx, rbx
	mov rbx, QWORD PTR [rdx+7808]
	mov r12, QWORD PTR [rdx+7816]
	mov r13, QWORD PTR [rdx+7824]
	mov r14, QWORD PTR [rdx+7832]
	ret
	.cfi_endproc
	.p2align 6
