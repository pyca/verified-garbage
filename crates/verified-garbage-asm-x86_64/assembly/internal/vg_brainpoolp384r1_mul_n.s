// The functions of `src/internal/vg_brainpoolp384r1_mul_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_mul_n:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	movq xmm6, rbx
	mov rbx, r8
	mov rax, QWORD PTR [rdi+r9*1]
	mov QWORD PTR [rdi+4048], rax
	mov rax, QWORD PTR [rdi+r9*1+8]
	mov QWORD PTR [rdi+4056], rax
	mov rax, QWORD PTR [rdi+r9*1+16]
	mov QWORD PTR [rdi+4064], rax
	mov rax, QWORD PTR [rdi+r9*1+24]
	mov QWORD PTR [rdi+4072], rax
	mov rax, QWORD PTR [rdi+r9*1+32]
	mov QWORD PTR [rdi+4080], rax
	mov rax, QWORD PTR [rdi+r9*1+40]
	mov QWORD PTR [rdi+4088], rax
	mov rcx, QWORD PTR [rdi+rbx*1]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	mov r8, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r9, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r10, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r11, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r12, rax
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r13, rax
	mov rsi, rdx
	mov r14, rsi
	xor r15d, r15d
	movabs rcx, 6701036469587655571
	imul rcx, r8
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+120]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+128]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r15, 0
	mov rcx, QWORD PTR [rdi+rbx*1+8]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	add r15, rsi
	adc r8, 0
	movabs rcx, 6701036469587655571
	imul rcx, r9
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r9, rax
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
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	add r15, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+rbx*1+16]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, 6701036469587655571
	imul rcx, r10
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r10, rax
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
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+rbx*1+24]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, 6701036469587655571
	imul rcx, r11
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r11, rax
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
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rcx, QWORD PTR [rdi+rbx*1+32]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	movabs rcx, 6701036469587655571
	imul rcx, r12
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r12, rax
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
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	mov rcx, QWORD PTR [rdi+rbx*1+40]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	add r11, rsi
	adc r12, 0
	movabs rcx, 6701036469587655571
	imul rcx, r13
	mov rax, QWORD PTR [rdi+112]
	mul rcx
	add r13, rax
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
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+136]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+144]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+152]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	add r11, rsi
	adc r12, 0
	mov QWORD PTR [rdi+4048], r14
	mov QWORD PTR [rdi+4056], r15
	mov QWORD PTR [rdi+4064], r8
	mov QWORD PTR [rdi+4072], r9
	mov QWORD PTR [rdi+4080], r10
	mov QWORD PTR [rdi+4088], r11
	sub r14, QWORD PTR [rdi+112]
	sbb r15, QWORD PTR [rdi+120]
	sbb r8, QWORD PTR [rdi+128]
	sbb r9, QWORD PTR [rdi+136]
	sbb r10, QWORD PTR [rdi+144]
	sbb r11, QWORD PTR [rdi+152]
	sbb r12, 0
	cmovb r14, QWORD PTR [rdi+4048]
	cmovb r15, QWORD PTR [rdi+4056]
	cmovb r8, QWORD PTR [rdi+4064]
	cmovb r9, QWORD PTR [rdi+4072]
	cmovb r10, QWORD PTR [rdi+4080]
	cmovb r11, QWORD PTR [rdi+4088]
	movq rbx, xmm6
	ret
	.cfi_endproc
	.p2align 6
