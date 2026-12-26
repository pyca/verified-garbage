// The functions of `src/internal/vg_secp256k1_jac_add_tail.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_jac_add_tail:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rdx, QWORD PTR [rdi+896]
	or rdx, QWORD PTR [rdi+904]
	or rdx, QWORD PTR [rdi+912]
	or rdx, QWORD PTR [rdi+920]
	test rdx, rdx
	je 20f
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+896]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+904]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+912]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+920]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+800], r12
	mov QWORD PTR [rdi+808], r13
	mov QWORD PTR [rdi+816], r8
	mov QWORD PTR [rdi+824], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+800]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+808]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+816]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+824]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+832], r12
	mov QWORD PTR [rdi+840], r13
	mov QWORD PTR [rdi+848], r8
	mov QWORD PTR [rdi+856], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+864]
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+872]
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+880]
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+888]
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	mov QWORD PTR [rdi+880], r8
	mov QWORD PTR [rdi+888], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+960]
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+968]
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+976]
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+984]
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+608], r12
	mov QWORD PTR [rdi+616], r13
	mov QWORD PTR [rdi+624], r8
	mov QWORD PTR [rdi+632], r9
	mov r8, QWORD PTR [rdi+608]
	mov r9, QWORD PTR [rdi+616]
	mov r10, QWORD PTR [rdi+624]
	mov r11, QWORD PTR [rdi+632]
	sub r8, QWORD PTR [rdi+832]
	sbb r9, QWORD PTR [rdi+840]
	sbb r10, QWORD PTR [rdi+848]
	sbb r11, QWORD PTR [rdi+856]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+128], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, QWORD PTR [rdi+608]
	mov r9, QWORD PTR [rdi+616]
	mov r10, QWORD PTR [rdi+624]
	mov r11, QWORD PTR [rdi+632]
	sub r8, QWORD PTR [rdi+864]
	sbb r9, QWORD PTR [rdi+872]
	sbb r10, QWORD PTR [rdi+880]
	sbb r11, QWORD PTR [rdi+888]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+128], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, QWORD PTR [rdi+608]
	mov r9, QWORD PTR [rdi+616]
	mov r10, QWORD PTR [rdi+624]
	mov r11, QWORD PTR [rdi+632]
	sub r8, QWORD PTR [rdi+864]
	sbb r9, QWORD PTR [rdi+872]
	sbb r10, QWORD PTR [rdi+880]
	sbb r11, QWORD PTR [rdi+888]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+128], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, QWORD PTR [rdi+864]
	mov r9, QWORD PTR [rdi+872]
	mov r10, QWORD PTR [rdi+880]
	mov r11, QWORD PTR [rdi+888]
	sub r8, QWORD PTR [rdi+608]
	sbb r9, QWORD PTR [rdi+616]
	sbb r10, QWORD PTR [rdi+624]
	sbb r11, QWORD PTR [rdi+632]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+128], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+960]
	mov rax, QWORD PTR [rdi+640]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+648]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+656]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+664]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+968]
	mov rax, QWORD PTR [rdi+640]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+648]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+656]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+664]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+976]
	mov rax, QWORD PTR [rdi+640]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+648]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+656]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+664]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+984]
	mov rax, QWORD PTR [rdi+640]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+648]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+656]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+664]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+640], r12
	mov QWORD PTR [rdi+648], r13
	mov QWORD PTR [rdi+656], r8
	mov QWORD PTR [rdi+664], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+928]
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+936]
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+944]
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+952]
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+928], r12
	mov QWORD PTR [rdi+936], r13
	mov QWORD PTR [rdi+944], r8
	mov QWORD PTR [rdi+952], r9
	mov r8, QWORD PTR [rdi+640]
	mov r9, QWORD PTR [rdi+648]
	mov r10, QWORD PTR [rdi+656]
	mov r11, QWORD PTR [rdi+664]
	sub r8, QWORD PTR [rdi+928]
	sbb r9, QWORD PTR [rdi+936]
	sbb r10, QWORD PTR [rdi+944]
	sbb r11, QWORD PTR [rdi+952]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+64]
	and rdx, rax
	mov QWORD PTR [rdi+128], rdx
	mov rdx, QWORD PTR [rdi+72]
	and rdx, rax
	mov QWORD PTR [rdi+136], rdx
	mov rdx, QWORD PTR [rdi+80]
	and rdx, rax
	mov QWORD PTR [rdi+144], rdx
	mov rdx, QWORD PTR [rdi+88]
	and rdx, rax
	mov QWORD PTR [rdi+152], rdx
	add r8, QWORD PTR [rdi+128]
	adc r9, QWORD PTR [rdi+136]
	adc r10, QWORD PTR [rdi+144]
	adc r11, QWORD PTR [rdi+152]
	mov QWORD PTR [rdi+640], r8
	mov QWORD PTR [rdi+648], r9
	mov QWORD PTR [rdi+656], r10
	mov QWORD PTR [rdi+664], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+672]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	movabs rcx, -2866531139136965327
	imul rcx, r8
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r9, rax
	adc rdx, 0
	add r9, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rcx, QWORD PTR [rdi+680]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	movabs rcx, -2866531139136965327
	imul rcx, r9
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r10, rax
	adc rdx, 0
	add r10, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rcx, QWORD PTR [rdi+688]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	movabs rcx, -2866531139136965327
	imul rcx, r10
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r11, rax
	adc rdx, 0
	add r11, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rcx, QWORD PTR [rdi+696]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	movabs rcx, -2866531139136965327
	imul rcx, r11
	mov rax, QWORD PTR [rdi+64]
	mul rcx
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+72]
	mul rcx
	add r12, rax
	adc rdx, 0
	add r12, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+80]
	mul rcx
	add r13, rax
	adc rdx, 0
	add r13, rsi
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+88]
	mul rcx
	add r8, rax
	adc rdx, 0
	add r8, rsi
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r12
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r13
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r8
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r9
	sbb rsi, QWORD PTR [rdi+88]
	sbb r10, 0
	cmovae r12, rax
	cmovae r13, rcx
	cmovae r8, rdx
	cmovae r9, rsi
	mov QWORD PTR [rdi+672], r12
	mov QWORD PTR [rdi+680], r13
	mov QWORD PTR [rdi+688], r8
	mov QWORD PTR [rdi+696], r9
	jmp 21f
20:
	mov rdx, QWORD PTR [rdi+960]
	or rdx, QWORD PTR [rdi+968]
	or rdx, QWORD PTR [rdi+976]
	or rdx, QWORD PTR [rdi+984]
	test rdx, rdx
	je 22f
	xor eax, eax
	mov QWORD PTR [rdi+608], rax
	mov QWORD PTR [rdi+616], rax
	mov QWORD PTR [rdi+624], rax
	mov QWORD PTR [rdi+632], rax
	movabs rax, 4294968273
	mov QWORD PTR [rdi+640], rax
	xor eax, eax
	mov QWORD PTR [rdi+648], rax
	mov QWORD PTR [rdi+656], rax
	mov QWORD PTR [rdi+664], rax
	xor eax, eax
	mov QWORD PTR [rdi+672], rax
	mov QWORD PTR [rdi+680], rax
	mov QWORD PTR [rdi+688], rax
	mov QWORD PTR [rdi+696], rax
	jmp 23f
22:
	call {vg_secp256k1_jac_double_core}
23:
21:
	ret
	.cfi_endproc
	.p2align 6
