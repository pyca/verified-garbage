// The functions of `src/internal/vg_rsa_cswap_words.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_cswap_words:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r14
	.cfi_undefined r15
	xor r14d, r14d
20:
	mov rax, QWORD PTR [rbx+r14*8]
	mov rdx, QWORD PTR [r10+r14*8]
	xor rax, rdx
	and rax, r15
	mov rdx, QWORD PTR [rbx+r14*8]
	xor rdx, rax
	mov QWORD PTR [rbx+r14*8], rdx
	mov rdx, QWORD PTR [r10+r14*8]
	xor rdx, rax
	mov QWORD PTR [r10+r14*8], rdx
	add r14, 1
	cmp r14, r12
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
