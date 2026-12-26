// The functions of `src/internal/vg_keccak_absorb_scratch_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_absorb_scratch_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov r15, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov rsi, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, r15
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, r15
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	call {vg_keccak_absorb_blocks_avx512}
	mov rbx, rdi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [rsi+512]
	mov r12, QWORD PTR [rsi+528]
	mov r13, QWORD PTR [rsi+536]
	mov r14, QWORD PTR [rsi+544]
	mov r15, QWORD PTR [rsi+552]
	ret
	.cfi_endproc
	.p2align 6
