// The functions of `src/internal/vg_p256_mul_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_mul_at:
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	xor r12d, r12d
	xor r13d, r13d
	mov rcx, QWORD PTR [rdi+r14*1]
	xor esi, esi
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+24]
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
	mov rcx, QWORD PTR [rdi+r14*1+8]
	xor esi, esi
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r9, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+24]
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
	mov rcx, QWORD PTR [rdi+r14*1+16]
	xor esi, esi
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r10, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+24]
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
	mov rcx, QWORD PTR [rdi+r14*1+24]
	xor esi, esi
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r11, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r12, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+16]
	mul rcx
	add rax, rsi
	adc rdx, 0
	add r13, rax
	adc rdx, 0
	mov rsi, rdx
	mov eax, r15d
	mov rax, QWORD PTR [rdi+rax*1+24]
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
	bswap r15
	mov r15d, r15d
	mov QWORD PTR [rdi+r15*1], r12
	mov QWORD PTR [rdi+r15*1+8], r13
	mov QWORD PTR [rdi+r15*1+16], r8
	mov QWORD PTR [rdi+r15*1+24], r9
	ret
	.p2align 6
