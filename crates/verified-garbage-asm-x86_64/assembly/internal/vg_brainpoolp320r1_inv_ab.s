// The functions of `src/internal/vg_brainpoolp320r1_inv_ab.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_ab:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r13
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3192], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3200], rdx
	mov rsi, r12
	xor rsi, rdx
	sub rsi, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3192]
	mov rax, rsi
	and rax, QWORD PTR [rdi+3200]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2944]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2992]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3136], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2952]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3000]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3144], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2960]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3008]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3152], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2968]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3016]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3160], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2976]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3024]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3168], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2984]
	xor rax, QWORD PTR [rdi+3192]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3032]
	xor rax, QWORD PTR [rdi+3200]
	mul rsi
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3176], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.cfi_endproc
	.p2align 6
