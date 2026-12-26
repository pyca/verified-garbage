// The functions of `src/internal/vg_chacha20_xor.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_xor:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rcx+256], rbx
	mov QWORD PTR [rcx+272], r12
	mov QWORD PTR [rcx+280], r13
	mov rbx, rdi
	movq xmm0, rsi
	mov r12, rdx
	mov r13, r8
	mov rsi, rcx
	test r12, r12
	je 20f
21:
	mov rdi, rbx
	call {vg_chacha20_block}
	movq r9, xmm0
	mov rdx, r12
	cmp r12, 64
	jb 22f
	mov edx, 64
22:
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 23f
24:
	mov r8, QWORD PTR [r9+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [r13+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 24b
23:
	cmp rcx, rdx
	je 25f
26:
	movzx eax, BYTE PTR [r9+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [r13+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 26b
25:
	mov eax, DWORD PTR [rbx+48]
	add eax, 1
	mov DWORD PTR [rbx+48], eax
	add r9, rdx
	movq xmm0, r9
	add r13, rdx
	sub r12, rdx
	jne 21b
20:
	mov rbx, QWORD PTR [rsi+256]
	mov r12, QWORD PTR [rsi+272]
	mov r13, QWORD PTR [rsi+280]
	ret
	.cfi_endproc
	.p2align 6
