// The functions of `src/internal/vg_cmac_aes_finalize_aesni.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_aes_finalize_aesni:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	cmp r8, 16
	je 20f
	xor eax, eax
	mov QWORD PTR [r9+2048], rax
	mov QWORD PTR [r9+2056], rax
	test r8, r8
	je 22f
	xor r10d, r10d
23:
	movzx eax, BYTE PTR [rcx+r10*1]
	mov BYTE PTR [r9+r10*1+2048], al
	add r10, 1
	cmp r10, r8
	jne 23b
22:
	mov eax, 128
	mov BYTE PTR [r9+r8*1+2048], al
	mov rax, QWORD PTR [r9+2048]
	xor rax, QWORD PTR [rdi+256]
	mov QWORD PTR [r9+2048], rax
	mov rax, QWORD PTR [r9+2056]
	xor rax, QWORD PTR [rdi+264]
	mov QWORD PTR [r9+2056], rax
	jmp 21f
20:
	mov rax, QWORD PTR [rcx]
	xor rax, QWORD PTR [rdi+240]
	mov QWORD PTR [r9+2048], rax
	mov rax, QWORD PTR [rcx+8]
	xor rax, QWORD PTR [rdi+248]
	mov QWORD PTR [r9+2056], rax
21:
	mov rax, QWORD PTR [r9+2048]
	xor rax, QWORD PTR [rdx]
	mov QWORD PTR [r9+2048], rax
	mov rax, QWORD PTR [r9+2056]
	xor rax, QWORD PTR [rdx+8]
	mov QWORD PTR [r9+2056], rax
	xor eax, eax
	mov QWORD PTR [rdx], rax
	mov QWORD PTR [rdx+8], rax
	mov rcx, rdx
	mov rdx, r9
	add rdx, 2048
	mov r8d, 1
	call {vg_aes_ctr32_aesni}
	ret
	.cfi_endproc
	.p2align 6
