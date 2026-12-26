// The functions of `src/internal/vg_rsa_store_be.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_store_be:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r14
	.cfi_undefined r15
	xor edx, edx
	mov r14, rsi
	add r14, rcx
20:
	mov rsi, rdx
	and rsi, 7
	je 21f
	jmp 22f
21:
	mov rsi, rdx
	shr rsi, 3
	mov rax, QWORD PTR [rbx+rsi*8]
	and rax, r15
22:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
