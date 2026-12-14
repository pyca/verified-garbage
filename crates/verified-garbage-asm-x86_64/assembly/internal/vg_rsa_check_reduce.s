// The functions of `src/internal/vg_rsa_check_reduce.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_reduce:
	.cfi_startproc
	.cfi_undefined 6
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
20:
	sub r13, 1
	mov r15, QWORD PTR [r9+r13*8]
	mov r11d, 64
21:
	mov rax, r15
	add rax, rax
	mov r15, rax
	sbb rbp, rbp
	xor edx, edx
	xor r14d, r14d
22:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb rbp, rbp
	add rdx, rdx
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rdx, rdx
	add r14, 1
	cmp r14, r12
	jne 22b
	xor eax, eax
	add rbp, rbp
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	add rdx, rdx
	sbb rax, 0
	sbb rbp, rbp
	xor r14d, r14d
23:
	mov rax, QWORD PTR [r8+r14*8]
	test rbp, rbp
	cmove rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 23b
	sub r11, 1
	jne 21b
	test r13, r13
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
