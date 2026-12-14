// The functions of `src/internal/vg_blake2b_finalize_scratch_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blake2b_finalize_scratch_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [rcx+512], rbx
	mov QWORD PTR [rcx+520], rbp
	mov QWORD PTR [rcx+528], r12
	mov QWORD PTR [rcx+536], r13
	mov QWORD PTR [rcx+544], r14
	mov QWORD PTR [rcx+552], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r14, rsi
	mov r13, r14
	sub r13, 1
	and r13, 127
	add r13, 1
	test r14, r14
	je 20f
	jmp 21f
20:
	xor r13d, r13d
21:
	xor r9d, r9d
	mov eax, 128
	sub rax, r13
	je 22f
23:
	mov BYTE PTR [rbx+r13*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 23b
22:
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 64
	mov edx, 1
	mov rcx, r14
	mov r8d, 1
	mov r9, r15
	call {vg_blake2b_compress_avx512}
	mov rbx, rdi
	mov r15, r9
	mov rax, QWORD PTR [rbx]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	mov QWORD PTR [rbp+56], rax
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	ret
	.cfi_endproc
	.p2align 6
