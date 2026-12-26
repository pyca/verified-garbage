// The functions of `src/internal/vg_rsa_load_be.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_load_be:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r14
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
20:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 21f
	jmp 22f
21:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
22:
	test rdx, rdx
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
