// The functions of `src/internal/vg_dsa_range_mask_above_one.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_range_mask_above_one:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r14
	.cfi_undefined r15
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor r11d, r11d
	xor r14d, r14d
20:
	add r11, r11
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r11, r11
	add r14, 1
	cmp r14, r12
	jne 20b
	mov r15, QWORD PTR [rbx]
	shr r15, 1
	mov r14d, 1
21:
	mov rax, QWORD PTR [rbx+r14*8]
	or r15, rax
	add r14, 1
	cmp r14, r12
	jne 21b
	cmp r15, 1
	sbb rax, rax
	xor rax, -1
	and rax, r11
	ret
	.cfi_endproc
	.p2align 6
