// The functions of `src/internal/vg_rsa_load_be.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_load_be:
	.cfi_startproc
	.cfi_undefined 6
	.cfi_undefined 14
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
20:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 21f
	jmp 22f
21:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
22:
	test rdx, rdx
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
