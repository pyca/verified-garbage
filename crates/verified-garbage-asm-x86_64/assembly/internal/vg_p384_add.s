// The functions of `src/internal/vg_p384_add.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_add:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8, QWORD PTR [rdi+rsi*1]
	mov r9, QWORD PTR [rdi+rsi*1+8]
	mov r10, QWORD PTR [rdi+rsi*1+16]
	mov r11, QWORD PTR [rdi+rsi*1+24]
	mov r12, QWORD PTR [rdi+rsi*1+32]
	mov r13, QWORD PTR [rdi+rsi*1+40]
	xor r14d, r14d
	add r8, QWORD PTR [rdi+rbx*1]
	adc r9, QWORD PTR [rdi+rbx*1+8]
	adc r10, QWORD PTR [rdi+rbx*1+16]
	adc r11, QWORD PTR [rdi+rbx*1+24]
	adc r12, QWORD PTR [rdi+rbx*1+32]
	adc r13, QWORD PTR [rdi+rbx*1+40]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov r14, rax
	shl r14, 1
	add r8, rcx
	adc r9, rdx
	adc r10, r14
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+r15*1], r8
	mov QWORD PTR [rdi+r15*1+8], r9
	mov QWORD PTR [rdi+r15*1+16], r10
	mov QWORD PTR [rdi+r15*1+24], r11
	mov QWORD PTR [rdi+r15*1+32], r12
	mov QWORD PTR [rdi+r15*1+40], r13
	ret
	.cfi_endproc
	.p2align 6
