// The functions of `src/internal/vg_rsa_check_pq.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_pq:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	call {vg_rsa_zero_arr_6}
	mov rsi, QWORD PTR [rdi+200]
	mov rcx, QWORD PTR [rdi+208]
	mov rbx, QWORD PTR [rdi+112]
	call {vg_rsa_load_be}
	mov r8, QWORD PTR [rdi+80]
	mov rbx, QWORD PTR [rdi+48]
	xor eax, eax
	mov rcx, rbx
	add rcx, rcx
	add rcx, 2
	xor r14d, r14d
20:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, rcx
	jne 20b
	mov r11, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+192]
	add r10, 7
	shr r10, 3
	mov r9, QWORD PTR [rdi+112]
	mov r12, QWORD PTR [rdi+208]
	add r12, 7
	shr r12, 3
	mov r8, QWORD PTR [rdi+80]
	call {vg_rsa_mul_rows}
	ret
	.cfi_endproc
	.p2align 6
