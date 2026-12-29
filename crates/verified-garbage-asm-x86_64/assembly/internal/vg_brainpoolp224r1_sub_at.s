// The functions of `src/internal/vg_brainpoolp224r1_sub_at.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_sub_at:
	mov r8, QWORD PTR [rdi+r14*1]
	mov r9, QWORD PTR [rdi+r14*1+8]
	mov r10, QWORD PTR [rdi+r14*1+16]
	mov r11, QWORD PTR [rdi+r14*1+24]
	sub r8, QWORD PTR [rdi+r15*1]
	sbb r9, QWORD PTR [rdi+r15*1+8]
	sbb r10, QWORD PTR [rdi+r15*1+16]
	sbb r11, QWORD PTR [rdi+r15*1+24]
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
	mov QWORD PTR [rdi+r13*1], r8
	mov QWORD PTR [rdi+r13*1+8], r9
	mov QWORD PTR [rdi+r13*1+16], r10
	mov QWORD PTR [rdi+r13*1+24], r11
	ret
	.p2align 6
