// The functions of `src/internal/vg_gf25519_mul2_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf25519_mul2_at:
	mov r14, QWORD PTR [rdi+rsi*1]
	mov r15, QWORD PTR [rdi+rsi*1+8]
	mov rcx, QWORD PTR [rdi+rsi*1+16]
	mov rsi, QWORD PTR [rdi+rsi*1+24]
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1]
	mul r14
	mov r8, rax
	mov r9, rdx
	xor r10d, r10d
	xor r11d, r11d
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1]
	mul r15
	add r9, rax
	adc r10, rdx
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul r14
	add r9, rax
	adc r10, rdx
	adc r11, 0
	xor r12d, r12d
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul r15
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul r14
	add r10, rax
	adc r11, rdx
	adc r12, 0
	xor r13d, r13d
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1]
	mul rsi
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul rcx
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul r15
	add r11, rax
	adc r12, rdx
	adc r13, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+24]
	mul r14
	add r11, rax
	adc r12, rdx
	adc r13, 0
	xor r14d, r14d
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul rsi
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul rcx
	add r12, rax
	adc r13, rdx
	adc r14, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+24]
	mul r15
	add r12, rax
	adc r13, rdx
	adc r14, 0
	xor r15d, r15d
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+24]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov eax, ebx
	mov rax, QWORD PTR [rdi+rax*1+24]
	mul rsi
	add r14, rax
	adc r15, rdx
	mov ecx, 38
	mov rax, r12
	mul rcx
	add r8, rax
	adc r9, rdx
	sbb rsi, rsi
	mov rax, r13
	mul rcx
	sub rdx, rsi
	add r9, rax
	adc r10, rdx
	sbb rsi, rsi
	mov rax, r14
	mul rcx
	sub rdx, rsi
	add r10, rax
	adc r11, rdx
	sbb rsi, rsi
	mov rax, r15
	mul rcx
	sub rdx, rsi
	add r11, rax
	adc rdx, 0
	mov r12, rdx
	add r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	shl r11, 1
	adc r12, r12
	shr r11, 1
	imul rax, r12, 19
	add r8, rax
	adc r9, 0
	adc r10, 0
	adc r11, 0
	bswap rbx
	mov ebx, ebx
	mov QWORD PTR [rdi+rbx*1], r8
	mov QWORD PTR [rdi+rbx*1+8], r9
	mov QWORD PTR [rdi+rbx*1+16], r10
	mov QWORD PTR [rdi+rbx*1+24], r11
	ret
	.p2align 6
