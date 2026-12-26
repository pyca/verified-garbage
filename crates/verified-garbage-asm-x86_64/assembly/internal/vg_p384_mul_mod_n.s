// The functions of `src/internal/vg_p384_mul_mod_n.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_mod_n:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov esi, esi
	mov edx, edx
	mov ecx, ecx
	movq xmm0, rbx
	movq xmm1, r12
	movq xmm2, r13
	movq xmm3, r14
	movq xmm4, r15
	movq xmm5, rsi
	mov rbx, rdx
	add rbx, rdi
	add rcx, rdi
	cmp rbx, rcx
	mov rax, QWORD PTR [rdi+4000]
	movq xmm7, rax
	mov rax, QWORD PTR [rdi+4008]
	movq xmm8, rax
	mov rax, QWORD PTR [rdi+4016]
	movq xmm9, rax
	mov rax, QWORD PTR [rdi+4024]
	movq xmm13, rax
	mov rax, QWORD PTR [rdi+4032]
	movq xmm11, rax
	mov rax, QWORD PTR [rdi+4040]
	movq xmm12, rax
	movabs rax, -1374695839762142861
	mov QWORD PTR [rdi+4000], rax
	movabs rax, 6348401684107011962
	mov QWORD PTR [rdi+4008], rax
	movabs rax, -4079331616924160545
	mov QWORD PTR [rdi+4016], rax
	mov rax, -1
	mov QWORD PTR [rdi+4024], rax
	mov QWORD PTR [rdi+4032], rax
	mov QWORD PTR [rdi+4040], rax
	mov r14, QWORD PTR [rcx]
	mov r15, QWORD PTR [rcx+8]
	mov r8, QWORD PTR [rcx+16]
	mov r9, QWORD PTR [rcx+24]
	mov r10, QWORD PTR [rcx+32]
	mov r11, QWORD PTR [rcx+40]
	mov QWORD PTR [rdi+4048], r14
	mov QWORD PTR [rdi+4056], r15
	mov QWORD PTR [rdi+4064], r8
	mov QWORD PTR [rdi+4072], r9
	mov QWORD PTR [rdi+4080], r10
	mov QWORD PTR [rdi+4088], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	xor r14d, r14d
	xor r15d, r15d
	mov rcx, QWORD PTR [rbx]
	mov rax, QWORD PTR [rdi+4048]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4056]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4064]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4072]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4080]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4088]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r15, 0
	movabs rcx, 7986114184663260229
	imul rcx, r8
	mov rax, QWORD PTR [rdi+4000]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4008]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4016]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4040]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r14, rsi
	adc r15, 0
	mov rcx, QWORD PTR [rbx+8]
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
	movabs rcx, 7986114184663260229
	imul rcx, r9
	mov rax, QWORD PTR [rdi+4000]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4008]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4016]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4040]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	add r15, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rbx+16]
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
	movabs rcx, 7986114184663260229
	imul rcx, r10
	mov rax, QWORD PTR [rdi+4000]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4008]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4016]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4040]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rbx+24]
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
	movabs rcx, 7986114184663260229
	imul rcx, r11
	mov rax, QWORD PTR [rdi+4000]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4008]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4016]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4040]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rcx, QWORD PTR [rbx+32]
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
	movabs rcx, 7986114184663260229
	imul rcx, r12
	mov rax, QWORD PTR [rdi+4000]
	mul rcx
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4008]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4016]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4040]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	add r10, rsi
	adc r11, 0
	mov rcx, QWORD PTR [rbx+40]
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
	movabs rcx, 7986114184663260229
	imul rcx, r13
	mov rax, QWORD PTR [rdi+4000]
	mul rcx
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4008]
	mul rcx
	add r14, rax
	adc rdx, 0
	add r14, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4016]
	mul rcx
	add r15, rax
	adc rdx, 0
	add r15, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4024]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4032]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+4040]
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
	sub r14, QWORD PTR [rdi+4000]
	sbb r15, QWORD PTR [rdi+4008]
	sbb r8, QWORD PTR [rdi+4016]
	sbb r9, QWORD PTR [rdi+4024]
	sbb r10, QWORD PTR [rdi+4032]
	sbb r11, QWORD PTR [rdi+4040]
	sbb r12, 0
	cmovb r14, QWORD PTR [rdi+4048]
	cmovb r15, QWORD PTR [rdi+4056]
	cmovb r8, QWORD PTR [rdi+4064]
	cmovb r9, QWORD PTR [rdi+4072]
	cmovb r10, QWORD PTR [rdi+4080]
	cmovb r11, QWORD PTR [rdi+4088]
	movq rbx, xmm5
	add rbx, rdi
	mov QWORD PTR [rbx], r14
	mov QWORD PTR [rbx+8], r15
	mov QWORD PTR [rbx+16], r8
	mov QWORD PTR [rbx+24], r9
	mov QWORD PTR [rbx+32], r10
	mov QWORD PTR [rbx+40], r11
	movq rax, xmm7
	mov QWORD PTR [rdi+4000], rax
	movq rax, xmm8
	mov QWORD PTR [rdi+4008], rax
	movq rax, xmm9
	mov QWORD PTR [rdi+4016], rax
	movq rax, xmm13
	mov QWORD PTR [rdi+4024], rax
	movq rax, xmm11
	mov QWORD PTR [rdi+4032], rax
	movq rax, xmm12
	mov QWORD PTR [rdi+4040], rax
	movq rbx, xmm0
	movq r12, xmm1
	movq r13, xmm2
	movq r14, xmm3
	movq r15, xmm4
	ret
	.cfi_endproc
	.p2align 6
