// The functions of `src/internal/vg_mldsa_expand_mask_poly8.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_expand_mask_poly8:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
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
	mov rsi, r14
	mov rdx, r13
	add rdx, 0
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 66
	mov rsi, r14
	mov rdx, r13
	add rdx, 1024
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 132
	mov rsi, r14
	mov rdx, r13
	add rdx, 2048
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 198
	mov rsi, r14
	mov rdx, r13
	add rdx, 3072
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 264
	mov rsi, r14
	mov rdx, r13
	add rdx, 4096
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 330
	mov rsi, r14
	mov rdx, r13
	add rdx, 5120
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 396
	mov rsi, r14
	mov rdx, r13
	add rdx, 6144
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdi, r12
	add rdi, 462
	mov rsi, r14
	mov rdx, r13
	add rdx, 7168
	mov rcx, rbx
	add rcx, 5440
	call {vg_mldsa_expand_mask_poly}
	mov rdx, rbx
	mov rbx, QWORD PTR [rdx+7808]
	mov r12, QWORD PTR [rdx+7816]
	mov r13, QWORD PTR [rdx+7824]
	mov r14, QWORD PTR [rdx+7832]
	ret
	.cfi_endproc
	.p2align 6
