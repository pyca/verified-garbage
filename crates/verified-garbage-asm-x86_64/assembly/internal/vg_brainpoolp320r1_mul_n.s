// The functions of `src/internal/vg_brainpoolp320r1_mul_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul_n:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	movq xmm6, rbx
	mov rbx, r8
	mov rax, QWORD PTR [rdi+r9*1]
	mov QWORD PTR [rdi+144], rax
	mov rax, QWORD PTR [rdi+r9*1+8]
	mov QWORD PTR [rdi+152], rax
	mov rax, QWORD PTR [rdi+r9*1+16]
	mov QWORD PTR [rdi+160], rax
	mov rax, QWORD PTR [rdi+r9*1+24]
	mov QWORD PTR [rdi+168], rax
	mov rax, QWORD PTR [rdi+r9*1+32]
	mov QWORD PTR [rdi+176], rax
	mov rcx, QWORD PTR [rdi+rbx*1]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r9, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+160]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r10, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+168]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r11, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+176]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r12, rax
	mov rsi, rdx
	mov r13, rsi
	xor r14d, r14d
	movabs rcx, 7873107118627373583
	imul rcx, r8
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r14, 0
	mov rcx, QWORD PTR [rdi+rbx*1+8]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+160]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+168]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+176]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r8, 0
	movabs rcx, 7873107118627373583
	imul rcx, r9
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r9, rax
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
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+rbx*1+16]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+160]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+168]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+176]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, 7873107118627373583
	imul rcx, r10
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r10, rax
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
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+rbx*1+24]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+160]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+168]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+176]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, 7873107118627373583
	imul rcx, r11
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r11, rax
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
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rcx, QWORD PTR [rdi+rbx*1+32]
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+160]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+168]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+176]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	movabs rcx, 7873107118627373583
	imul rcx, r12
	mov rax, QWORD PTR [rdi+104]
	mul rcx
	add r12, rax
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
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	mov QWORD PTR [rdi+144], r13
	mov QWORD PTR [rdi+152], r14
	mov QWORD PTR [rdi+160], r8
	mov QWORD PTR [rdi+168], r9
	mov QWORD PTR [rdi+176], r10
	sub r13, QWORD PTR [rdi+104]
	sbb r14, QWORD PTR [rdi+112]
	sbb r8, QWORD PTR [rdi+120]
	sbb r9, QWORD PTR [rdi+128]
	sbb r10, QWORD PTR [rdi+136]
	sbb r11, 0
	cmovb r13, QWORD PTR [rdi+144]
	cmovb r14, QWORD PTR [rdi+152]
	cmovb r8, QWORD PTR [rdi+160]
	cmovb r9, QWORD PTR [rdi+168]
	cmovb r10, QWORD PTR [rdi+176]
	movq rbx, xmm6
	ret
	.cfi_endproc
	.p2align 6
