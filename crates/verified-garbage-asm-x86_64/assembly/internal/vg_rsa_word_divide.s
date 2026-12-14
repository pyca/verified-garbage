// The functions of `src/internal/vg_rsa_word_divide.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_word_divide:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	call {vg_rsa_normalize}
	call {vg_rsa_zero_3}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rax, r12
	shr r12, 1
	sub rax, r12
	add rax, 1
	shl rax, 3
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	add rsi, rax
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	sub r12, 1
	call {vg_rsa_copy_words}
	call {vg_rsa_recip_setup}
	call {vg_rsa_recip}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbp, r9
	add rbp, rbp
	add rbp, rbp
	add rbp, rbp
	add rbp, rbp
	add rbp, rdi
	add rbp, 256
	mov rax, r12
	shr r12, 1
	sub rax, r12
	add rax, 1
	mov QWORD PTR [rbp+16], rax
	call {vg_rsa_divide_words}
	ret
	.cfi_endproc
	.p2align 6
