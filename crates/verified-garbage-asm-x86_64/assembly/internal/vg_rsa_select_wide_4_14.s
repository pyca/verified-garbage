// The functions of `src/internal/vg_rsa_select_wide_4_14.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_select_wide_4_14:
	.cfi_startproc
	.cfi_undefined r12
	.cfi_undefined r14
	.cfi_undefined r15
	mov r12, QWORD PTR [rdi+48]
	mov r9, QWORD PTR [rdi+224]
	add r12, r12
	add r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	mov r15, QWORD PTR [rdi+216]
	xor r14d, r14d
20:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
