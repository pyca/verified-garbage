// The functions of `src/internal/vg_ed25519_scalar_reduce.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_scalar_reduce:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [rdx], rbx
	mov QWORD PTR [rdx+8], rbp
	mov QWORD PTR [rdx+16], r12
	mov QWORD PTR [rdx+24], r13
	mov QWORD PTR [rdx+32], r14
	mov QWORD PTR [rdx+40], r15
	mov QWORD PTR [rdx+48], rdi
	mov rdi, rdx
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	mov ebx, 64
20:
	sub rbx, 8
	mov rax, QWORD PTR [rsi+rbx*1]
	mov rbp, r10
	shr rbp, 60
	mov rcx, r11
	add rcx, rcx
	add rcx, rcx
	add rcx, rcx
	add rcx, rcx
	or rbp, rcx
	mov r12, r11
	shr r12, 60
	movabs rcx, 1152921504606846975
	and r10, rcx
	mov r11, r10
	mov r10, r9
	mov r9, r8
	mov r8, rax
	mov rax, rbp
	movabs rcx, 6346243789798364141
	mul rcx
	mov r13, rax
	mov r14, rdx
	mov rax, rbp
	movabs rcx, 1503914060200516822
	mul rcx
	add r14, rax
	adc rdx, 0
	mov r15, rdx
	xor ecx, ecx
	sub rcx, r12
	movabs rax, 6346243789798364141
	and rax, rcx
	movabs rdx, 1503914060200516822
	and rdx, rcx
	add r14, rax
	adc r15, rdx
	movabs rax, 6346243789798364141
	sub rax, r13
	movabs rcx, 1503914060200516822
	sbb rcx, r14
	mov edx, 0
	sbb rdx, r15
	movabs rbp, 1152921504606846976
	sbb rbp, 0
	add r8, rax
	adc r9, rcx
	adc r10, rdx
	adc r11, rbp
	mov r12, r8
	mov r13, r9
	mov r14, r10
	mov r15, r11
	movabs rcx, 6346243789798364141
	sub r8, rcx
	movabs rcx, 1503914060200516822
	sbb r9, rcx
	sbb r10, 0
	movabs rcx, 1152921504606846976
	sbb r11, rcx
	sbb rax, rax
	xor r12, r8
	and r12, rax
	xor r8, r12
	xor r13, r9
	and r13, rax
	xor r9, r13
	xor r14, r10
	and r14, rax
	xor r10, r14
	xor r15, r11
	and r15, rax
	xor r11, r15
	test rbx, rbx
	jne 20b
	mov rdx, rdi
	mov rdi, QWORD PTR [rdx+48]
	mov rbx, QWORD PTR [rdx]
	mov rbp, QWORD PTR [rdx+8]
	mov r12, QWORD PTR [rdx+16]
	mov r13, QWORD PTR [rdx+24]
	mov r14, QWORD PTR [rdx+32]
	mov r15, QWORD PTR [rdx+40]
	mov QWORD PTR [rdi], r8
	mov QWORD PTR [rdi+8], r9
	mov QWORD PTR [rdi+16], r10
	mov QWORD PTR [rdi+24], r11
	ret
	.cfi_endproc
	.p2align 6
