// The functions of `src/internal/vg_rsa_word_guard.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_word_guard:
	.cfi_startproc
	.cfi_undefined r12
	mov rax, r12
	and rax, 1
	mov rcx, r12
	shl rcx, 3
	xor rcx, QWORD PTR [rdi+144]
	or rax, rcx
	mov rcx, QWORD PTR [rdi+168]
	shl rcx, 1
	xor rcx, QWORD PTR [rdi+144]
	or rax, rcx
	mov rcx, QWORD PTR [rdi+168]
	xor rcx, QWORD PTR [rdi+184]
	or rax, rcx
	movzx ecx, BYTE PTR [rdx]
	shr rcx, 7
	xor rcx, 1
	or rax, rcx
	ret
	.cfi_endproc
	.p2align 6
