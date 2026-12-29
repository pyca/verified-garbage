// The functions of `src/internal/vg_ed448_r64_decode_sign.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r64_decode_sign:
	mov r15d, 1
	mov r8, QWORD PTR [rdi+448]
	mov r9, QWORD PTR [rdi+456]
	mov r10, QWORD PTR [rdi+464]
	mov r11, QWORD PTR [rdi+472]
	mov r12, QWORD PTR [rdi+480]
	mov r13, QWORD PTR [rdi+488]
	mov r14, QWORD PTR [rdi+496]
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
	mov rax, QWORD PTR [rdi+448]
	xor r8, rax
	and r8, r15
	xor r8, rax
	mov rax, QWORD PTR [rdi+456]
	xor r9, rax
	and r9, r15
	xor r9, rax
	mov rax, QWORD PTR [rdi+464]
	xor r10, rax
	and r10, r15
	xor r10, rax
	mov rax, QWORD PTR [rdi+472]
	xor r11, rax
	and r11, r15
	xor r11, rax
	mov rax, QWORD PTR [rdi+480]
	xor r12, rax
	and r12, r15
	xor r12, rax
	mov rax, QWORD PTR [rdi+488]
	xor r13, rax
	and r13, r15
	xor r13, rax
	mov rax, QWORD PTR [rdi+496]
	xor r14, rax
	and r14, r15
	xor r14, rax
	mov rcx, r8
	and rcx, 1
	mov rax, QWORD PTR [rdi+1696]
	xor rcx, rax
	xor edx, edx
	sub rdx, rcx
	mov QWORD PTR [rdi+1704], rdx
	mov rdx, r8
	or rdx, r9
	or rdx, r10
	or rdx, r11
	or rdx, r12
	or rdx, r13
	or rdx, r14
	cmp rdx, 1
	mov edx, 0
	adc rdx, 0
	and rdx, rax
	mov rax, QWORD PTR [rdi+1688]
	or rax, rdx
	mov QWORD PTR [rdi+1688], rax
	ret
	.p2align 6
