// The functions of `src/internal/vg_p256_comb_madd.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_comb_madd:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+704]
	xor esi, esi
	mov rax, QWORD PTR [rdi+576]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+584]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+592]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+600]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+712]
	xor esi, esi
	mov rax, QWORD PTR [rdi+576]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+584]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+592]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+600]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+720]
	xor esi, esi
	mov rax, QWORD PTR [rdi+576]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+584]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+592]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+600]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+728]
	xor esi, esi
	mov rax, QWORD PTR [rdi+576]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+584]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+592]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+600]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	mov rcx, QWORD PTR [rdi+736]
	xor esi, esi
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+744]
	xor esi, esi
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+752]
	xor esi, esi
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+760]
	xor esi, esi
	mov rax, QWORD PTR [rdi+960]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+968]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+976]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+984]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	mov r8, QWORD PTR [rdi+800]
	mov r9, QWORD PTR [rdi+808]
	mov r10, QWORD PTR [rdi+816]
	mov r11, QWORD PTR [rdi+824]
	sub r8, QWORD PTR [rdi+512]
	sbb r9, QWORD PTR [rdi+520]
	sbb r10, QWORD PTR [rdi+528]
	sbb r11, QWORD PTR [rdi+536]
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
	mov QWORD PTR [rdi+800], r8
	mov QWORD PTR [rdi+808], r9
	mov QWORD PTR [rdi+816], r10
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+832]
	mov r9, QWORD PTR [rdi+840]
	mov r10, QWORD PTR [rdi+848]
	mov r11, QWORD PTR [rdi+856]
	sub r8, QWORD PTR [rdi+544]
	sbb r9, QWORD PTR [rdi+552]
	sbb r10, QWORD PTR [rdi+560]
	sbb r11, QWORD PTR [rdi+568]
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
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+800]
	xor esi, esi
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+808]
	xor esi, esi
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+816]
	xor esi, esi
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+824]
	xor esi, esi
	mov rax, QWORD PTR [rdi+800]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+808]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+816]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+824]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	mov rcx, QWORD PTR [rdi+800]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+808]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+816]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+824]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+512]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+520]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+528]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+536]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+576]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+584]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+592]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+600]
	xor esi, esi
	mov rax, QWORD PTR [rdi+864]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+872]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+960]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+968]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+976]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+984]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	mov QWORD PTR [rdi+1024], r12
	mov QWORD PTR [rdi+1032], r13
	mov QWORD PTR [rdi+1040], r8
	mov QWORD PTR [rdi+1048], r9
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+832]
	xor esi, esi
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+840]
	xor esi, esi
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+848]
	xor esi, esi
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+856]
	xor esi, esi
	mov rax, QWORD PTR [rdi+832]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+840]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+848]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+856]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	sub r8, QWORD PTR [rdi+896]
	sbb r9, QWORD PTR [rdi+904]
	sbb r10, QWORD PTR [rdi+912]
	sbb r11, QWORD PTR [rdi+920]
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
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, QWORD PTR [rdi+608]
	mov r9, QWORD PTR [rdi+616]
	mov r10, QWORD PTR [rdi+624]
	mov r11, QWORD PTR [rdi+632]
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
	mov QWORD PTR [rdi+608], r8
	mov QWORD PTR [rdi+616], r9
	mov QWORD PTR [rdi+624], r10
	mov QWORD PTR [rdi+632], r11
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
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
	mov QWORD PTR [rdi+928], r8
	mov QWORD PTR [rdi+936], r9
	mov QWORD PTR [rdi+944], r10
	mov QWORD PTR [rdi+952], r11
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+832]
	xor esi, esi
	mov rax, QWORD PTR [rdi+928]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+936]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+944]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+952]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+840]
	xor esi, esi
	mov rax, QWORD PTR [rdi+928]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+936]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+944]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+952]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+848]
	xor esi, esi
	mov rax, QWORD PTR [rdi+928]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+936]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+944]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+952]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+856]
	xor esi, esi
	mov rax, QWORD PTR [rdi+928]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+936]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+944]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+952]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+544]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	add r12, rsi
	adc r13, 0
	mov rax, r8
	shl rax, 32
	mov rdx, r8
	shr rdx, 32
	mov rcx, r8
	sub rcx, rax
	mov rsi, r8
	sbb rsi, rdx
	add r9, rax
	adc r10, rdx
	adc r11, rcx
	adc r12, rsi
	adc r13, 0
	xor r8d, r8d
	mov rcx, QWORD PTR [rdi+552]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	add r13, rsi
	adc r8, 0
	mov rax, r9
	shl rax, 32
	mov rdx, r9
	shr rdx, 32
	mov rcx, r9
	sub rcx, rax
	mov rsi, r9
	sbb rsi, rdx
	add r10, rax
	adc r11, rdx
	adc r12, rcx
	adc r13, rsi
	adc r8, 0
	xor r9d, r9d
	mov rcx, QWORD PTR [rdi+560]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	add r8, rsi
	adc r9, 0
	mov rax, r10
	shl rax, 32
	mov rdx, r10
	shr rdx, 32
	mov rcx, r10
	sub rcx, rax
	mov rsi, r10
	sbb rsi, rdx
	add r11, rax
	adc r12, rdx
	adc r13, rcx
	adc r8, rsi
	adc r9, 0
	xor r10d, r10d
	mov rcx, QWORD PTR [rdi+568]
	xor esi, esi
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	add r9, rsi
	adc r10, 0
	mov rax, r11
	shl rax, 32
	mov rdx, r11
	shr rdx, 32
	mov rcx, r11
	sub rcx, rax
	mov rsi, r11
	sbb rsi, rdx
	add r12, rax
	adc r13, rdx
	adc r8, rcx
	adc r9, rsi
	adc r10, 0
	xor r11d, r11d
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
	mov QWORD PTR [rdi+896], r12
	mov QWORD PTR [rdi+904], r13
	mov QWORD PTR [rdi+912], r8
	mov QWORD PTR [rdi+920], r9
	mov r8, QWORD PTR [rdi+928]
	mov r9, QWORD PTR [rdi+936]
	mov r10, QWORD PTR [rdi+944]
	mov r11, QWORD PTR [rdi+952]
	sub r8, QWORD PTR [rdi+896]
	sbb r9, QWORD PTR [rdi+904]
	sbb r10, QWORD PTR [rdi+912]
	sbb r11, QWORD PTR [rdi+920]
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
	ret
	.cfi_endproc
	.p2align 6
