// The functions of `src/internal/vg_brainpoolp224r1_add_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_add_at:
	mov r8, QWORD PTR [rdi+r14*1]
	mov r9, QWORD PTR [rdi+r14*1+8]
	mov r10, QWORD PTR [rdi+r14*1+16]
	mov r11, QWORD PTR [rdi+r14*1+24]
	xor r12d, r12d
	add r8, QWORD PTR [rdi+r15*1]
	adc r9, QWORD PTR [rdi+r15*1+8]
	adc r10, QWORD PTR [rdi+r15*1+16]
	adc r11, QWORD PTR [rdi+r15*1+24]
	adc r12, 0
	mov rax, r8
	sub rax, QWORD PTR [rdi+64]
	mov rcx, r9
	sbb rcx, QWORD PTR [rdi+72]
	mov rdx, r10
	sbb rdx, QWORD PTR [rdi+80]
	mov rsi, r11
	sbb rsi, QWORD PTR [rdi+88]
	sbb r12, 0
	cmovae r8, rax
	cmovae r9, rcx
	cmovae r10, rdx
	cmovae r11, rsi
	mov QWORD PTR [rdi+r13*1], r8
	mov QWORD PTR [rdi+r13*1+8], r9
	mov QWORD PTR [rdi+r13*1+16], r10
	mov QWORD PTR [rdi+r13*1+24], r11
	ret
	.p2align 6
