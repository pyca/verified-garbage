// The functions of `src/internal/vg_brainpoolp256r1_inv_ab.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_inv_ab:
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2584], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+2592], rdx
	mov rbp, r12
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+2584]
	mov rax, rbp
	and rax, QWORD PTR [rdi+2592]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2376]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2416]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2536], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2384]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2424]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2544], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2392]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2432]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2552], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2400]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2440]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2560], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+2408]
	xor rax, QWORD PTR [rdi+2584]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+2448]
	xor rax, QWORD PTR [rdi+2592]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+2568], r8
	mov r8, r13
	xor r13d, r13d
	ret
	.p2align 6
