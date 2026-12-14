// The functions of `src/internal/vg_aes_ctr_aesni_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ctr_aesni_core:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [r9+2064], rbx
	mov QWORD PTR [r9+2072], rbp
	mov QWORD PTR [r9+2080], r12
	mov QWORD PTR [r9+2088], r13
	mov QWORD PTR [r9+2096], r14
	mov QWORD PTR [r9+2104], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov eax, DWORD PTR [r12+12]
	bswap eax
	movabs rcx, 4294967296
	sub rcx, rax
	cmp r14, rcx
	cmovb rcx, r14
	mov QWORD PTR [r15+2048], rcx
	mov rdi, rbx
	mov rsi, rbp
	mov rdx, r12
	mov r8, rcx
	mov rcx, r13
	mov r9, r15
	call {vg_aes_ctr32_aesni}
	mov rax, QWORD PTR [r15+2048]
	sub r14, rax
	shl rax, 4
	add r13, rax
	mov eax, DWORD PTR [r12+12]
	test eax, eax
	je 22f
	jmp 23f
22:
	mov rax, QWORD PTR [r12+8]
	bswap rax
	mov rcx, QWORD PTR [r12]
	bswap rcx
	movabs rdx, 4294967296
	add rax, rdx
	adc rcx, 0
	bswap rax
	bswap rcx
	mov QWORD PTR [r12+8], rax
	mov QWORD PTR [r12], rcx
23:
	test r14, r14
	jne 21b
20:
	mov rbx, QWORD PTR [r15+2064]
	mov rbp, QWORD PTR [r15+2072]
	mov r12, QWORD PTR [r15+2080]
	mov r13, QWORD PTR [r15+2088]
	mov r14, QWORD PTR [r15+2096]
	mov r15, QWORD PTR [r15+2104]
	ret
	.cfi_endproc
	.p2align 6
