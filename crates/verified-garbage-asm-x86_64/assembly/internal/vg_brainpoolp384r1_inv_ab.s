// The functions of `src/internal/vg_brainpoolp384r1_inv_ab.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_ab:
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r12
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3512]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3568]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3520]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3576]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3528]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3584]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3536]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3592]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3544]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3600]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3552]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3608]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3560]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3616]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.p2align 6
