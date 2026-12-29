// The functions of `src/internal/vg_ed448_r64_decode_y.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r64_decode_y:
	mov r8, QWORD PTR [rsi]
	mov r9, QWORD PTR [rsi+8]
	mov r10, QWORD PTR [rsi+16]
	mov r11, QWORD PTR [rsi+24]
	mov r12, QWORD PTR [rsi+32]
	mov r13, QWORD PTR [rsi+40]
	mov r14, QWORD PTR [rsi+48]
	mov QWORD PTR [rdi+512], r8
	mov QWORD PTR [rdi+520], r9
	mov QWORD PTR [rdi+528], r10
	mov QWORD PTR [rdi+536], r11
	mov QWORD PTR [rdi+544], r12
	mov QWORD PTR [rdi+552], r13
	mov QWORD PTR [rdi+560], r14
	movzx edx, BYTE PTR [rsi+56]
	mov rax, rdx
	shr rax, 7
	mov QWORD PTR [rdi+1696], rax
	and rdx, 127
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	mov r15d, 1
	mov r8, QWORD PTR [rdi+512]
	mov r9, QWORD PTR [rdi+520]
	mov r10, QWORD PTR [rdi+528]
	mov r11, QWORD PTR [rdi+536]
	mov r12, QWORD PTR [rdi+544]
	mov r13, QWORD PTR [rdi+552]
	mov r14, QWORD PTR [rdi+560]
	mov rax, r15
	ror rax, 32
	add r8, r15
	adc r9, 0
	adc r10, 0
	adc r11, rax
	adc r12, 0
	adc r13, 0
	adc r14, 0
	sbb r15, r15
	mov rax, QWORD PTR [rdi+512]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+520]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+528]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+536]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+544]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+552]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+560]
	xor r14, rax
	and r14, r15
	xor r14, rax
	xor edx, edx
	mov rax, QWORD PTR [rdi+512]
	xor rax, r8
	or rdx, rax
	mov rax, QWORD PTR [rdi+520]
	xor rax, r9
	or rdx, rax
	mov rax, QWORD PTR [rdi+528]
	xor rax, r10
	or rdx, rax
	mov rax, QWORD PTR [rdi+536]
	xor rax, r11
	or rdx, rax
	mov rax, QWORD PTR [rdi+544]
	xor rax, r12
	or rdx, rax
	mov rax, QWORD PTR [rdi+552]
	xor rax, r13
	or rdx, rax
	mov rax, QWORD PTR [rdi+560]
	xor rax, r14
	or rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	ret
	.p2align 6
