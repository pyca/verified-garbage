// The functions of `src/internal/vg_p384_sub.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_sub:
	add rdx, rdi
	add rcx, rdi
	mov r8, QWORD PTR [rdx]
	mov r9, QWORD PTR [rdx+8]
	mov r10, QWORD PTR [rdx+16]
	mov r11, QWORD PTR [rdx+24]
	mov r12, QWORD PTR [rdx+32]
	mov r13, QWORD PTR [rdx+40]
	sub r8, QWORD PTR [rcx]
	sbb r9, QWORD PTR [rcx+8]
	sbb r10, QWORD PTR [rcx+16]
	sbb r11, QWORD PTR [rcx+24]
	sbb r12, QWORD PTR [rcx+32]
	sbb r13, QWORD PTR [rcx+40]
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
	mov QWORD PTR [rdi+rsi*1], r8
	mov QWORD PTR [rdi+rsi*1+8], r9
	mov QWORD PTR [rdi+rsi*1+16], r10
	mov QWORD PTR [rdi+rsi*1+24], r11
	mov QWORD PTR [rdi+rsi*1+32], r12
	mov QWORD PTR [rdi+rsi*1+40], r13
	ret
	.p2align 6
