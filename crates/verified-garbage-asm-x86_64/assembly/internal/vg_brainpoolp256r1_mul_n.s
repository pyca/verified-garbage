// The functions of `src/internal/vg_brainpoolp256r1_mul_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_mul_n:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rcx, QWORD PTR [rdi+r14*1]
	mov rax, QWORD PTR [rdi+r15*1]
	mul rcx
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r9, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r10, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+24]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r11, rax
	mov rsi, rdx
	mov r12, rsi
	xor r13d, r13d
	movabs rcx, -288302128752750871
	imul rcx, r8
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+r14*1+8]
	mov rax, QWORD PTR [rdi+r15*1]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+8]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+16]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+24]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -288302128752750871
	imul rcx, r9
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+r14*1+16]
	mov rax, QWORD PTR [rdi+r15*1]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+8]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+16]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+24]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -288302128752750871
	imul rcx, r10
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+r14*1+24]
	mov rax, QWORD PTR [rdi+r15*1]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+8]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+16]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+r15*1+24]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -288302128752750871
	imul rcx, r11
	mov rax, QWORD PTR [rdi+96]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+96]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+104]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+112]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+120]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	ret
	.cfi_endproc
	.p2align 6
