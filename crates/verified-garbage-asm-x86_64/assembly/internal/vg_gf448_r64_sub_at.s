// The functions of `src/internal/vg_gf448_r64_sub_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r64_sub_at:
	mov r8d, edx
	mov r8, QWORD PTR [rdi+r8*1]
	mov r9d, edx
	mov r9, QWORD PTR [rdi+r9*1+8]
	mov r10d, edx
	mov r10, QWORD PTR [rdi+r10*1+16]
	mov r11d, edx
	mov r11, QWORD PTR [rdi+r11*1+24]
	mov r12d, edx
	mov r12, QWORD PTR [rdi+r12*1+32]
	mov r13d, edx
	mov r13, QWORD PTR [rdi+r13*1+40]
	mov r14d, edx
	mov r14, QWORD PTR [rdi+r14*1+48]
	sub r8, QWORD PTR [rdi+rcx*1]
	sbb r9, QWORD PTR [rdi+rcx*1+8]
	sbb r10, QWORD PTR [rdi+rcx*1+16]
	sbb r11, QWORD PTR [rdi+rcx*1+24]
	sbb r12, QWORD PTR [rdi+rcx*1+32]
	sbb r13, QWORD PTR [rdi+rcx*1+40]
	sbb r14, QWORD PTR [rdi+rcx*1+48]
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	mov r15d, 0
	adc r15, 0
	mov rax, r15
	ror rax, 32
	sub r8, r15
	sbb r9, 0
	sbb r10, 0
	sbb r11, rax
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	bswap rdx
	mov edx, edx
	mov QWORD PTR [rdi+rdx*1], r8
	mov QWORD PTR [rdi+rdx*1+8], r9
	mov QWORD PTR [rdi+rdx*1+16], r10
	mov QWORD PTR [rdi+rdx*1+24], r11
	mov QWORD PTR [rdi+rdx*1+32], r12
	mov QWORD PTR [rdi+rdx*1+40], r13
	mov QWORD PTR [rdi+rdx*1+48], r14
	ret
	.p2align 6
