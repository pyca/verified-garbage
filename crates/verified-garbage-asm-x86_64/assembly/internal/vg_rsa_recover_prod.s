// The functions of `src/internal/vg_rsa_recover_prod.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_prod:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	call {vg_rsa_zero_10}
	call {vg_rsa_zero_11}
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, rdi
	add r10, 256
	mov r15, r9
	add r15, r15
	add r15, r15
	add r15, r15
	add r15, r9
	add r15, rdi
	add r15, 256
	mov r11, QWORD PTR [rdi+160]
	add r11, 7
	shr r11, 3
	xor r13d, r13d
20:
	mov rcx, QWORD PTR [rbx+r13*8]
	mov r8, r13
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, r10
	mov r9, r15
	xor ebp, ebp
	xor r14d, r14d
21:
	mov rax, QWORD PTR [r9+r14*8]
	mul rcx
	add rax, QWORD PTR [r8+r14*8]
	adc rdx, 0
	add rax, rbp
	adc rdx, 0
	mov QWORD PTR [r8+r14*8], rax
	mov rbp, rdx
	add r14, 1
	cmp r14, r12
	jne 21b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, rbp
	mov QWORD PTR [r8+r12*8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8+8], rax
	add r13, 1
	cmp r13, r11
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
