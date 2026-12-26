// The functions of `src/internal/vg_brainpoolp512r1_inv_ab.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_ab:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5016], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+5024], rdx
	mov rsi, r12
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+5016]
	mov rax, rsi
	and rax, QWORD PTR [rdi+5024]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4648]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4720]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4936], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4656]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4728]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4944], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4664]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4736]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4952], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4672]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4744]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4960], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4680]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4752]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4968], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4688]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4760]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4976], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4696]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4768]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4984], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4704]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4776]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+4992], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+4712]
	xor rax, QWORD PTR [rdi+5016]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+4784]
	xor rax, QWORD PTR [rdi+5024]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+5000], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.cfi_endproc
	.p2align 6
