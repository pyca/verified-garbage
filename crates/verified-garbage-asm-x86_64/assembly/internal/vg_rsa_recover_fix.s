// The functions of `src/internal/vg_rsa_recover_fix.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_fix:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 14
	.cfi_undefined 15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	shr r12, 1
	sub r12, 2
	mov rcx, QWORD PTR [rdi+200]
	sub rcx, 1
	sub r12, rcx
	add r12, 2
	shl rcx, 3
	add r10, rcx
	add rbx, rcx
	add rbx, rcx
	mov r8, rbx
	mov rax, QWORD PTR [rbx+r12*8-8]
	add rax, rax
	sbb r15, r15
	xor ebp, ebp
	xor r14d, r14d
20:
	mov rax, QWORD PTR [r10+r14*8]
	and rax, r15
	add rbp, rbp
	adc rax, QWORD PTR [r8+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 20b
	mov r11, r15
	and r11, 2
	mov rax, QWORD PTR [r10]
	mov rdx, QWORD PTR [r10+8]
	sub rax, r11
	sbb rdx, 0
	mov QWORD PTR [r10], rax
	mov QWORD PTR [r10+8], rdx
	ret
	.cfi_endproc
	.p2align 6
