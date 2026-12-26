// The functions of `src/internal/vg_rsa_check_reduce.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_reduce:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
20:
	sub r13, 1
	mov r15, QWORD PTR [r9+r13*8]
	mov r11d, 64
21:
	mov rax, r15
	add rax, rax
	mov r15, rax
	sbb rcx, rcx
	xor edx, edx
	xor r14d, r14d
22:
	add rcx, rcx
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb rcx, rcx
	add rdx, rdx
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rdx, rdx
	add r14, 1
	cmp r14, r12
	jne 22b
	xor eax, eax
	add rcx, rcx
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	add rdx, rdx
	sbb rax, 0
	sbb rcx, rcx
	xor r14d, r14d
23:
	mov rax, QWORD PTR [r8+r14*8]
	test rcx, rcx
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
