// The functions of `src/internal/vg_rsa_mul_rows.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_mul_rows:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	xor r13d, r13d
20:
	mov rcx, QWORD PTR [r11+r13*8]
	xor r15d, r15d
	xor r14d, r14d
21:
	mov rax, QWORD PTR [r9+r14*8]
	mul rcx
	add rax, QWORD PTR [r8+r14*8]
	adc rdx, 0
	add rax, r15
	adc rdx, 0
	mov QWORD PTR [r8+r14*8], rax
	mov r15, rdx
	add r14, 1
	cmp r14, r12
	jne 21b
	mov rax, QWORD PTR [r8+r12*8]
	add rax, r15
	mov QWORD PTR [r8+r12*8], rax
	mov rax, QWORD PTR [r8+r12*8+8]
	adc rax, 0
	mov QWORD PTR [r8+r12*8+8], rax
	add r8, 8
	add r13, 1
	cmp r13, r10
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
