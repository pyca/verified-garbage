// The functions of `src/internal/vg_chacha20_poly1305_xor_last.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_xor_last:
	.cfi_startproc
	.cfi_undefined rbx
	test rdx, rdx
	mov ecx, 0
	mov rax, rdx
	shr rax, 5
	je 20f
21:
	vmovdqu ymm0, YMMWORD PTR [rbx+rcx*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1]
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rbx+rcx*1], ymm0
	add rcx, 32
	sub rax, 1
	jne 21b
20:
	mov rdi, rbx
	add rdi, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 22f
23:
	mov r8, QWORD PTR [rdi+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 23b
22:
	cmp rcx, rdx
	je 24f
25:
	movzx eax, BYTE PTR [rdi+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 25b
24:
	vzeroupper
	mov rcx, r9
	mov edx, 0
	ret
	.cfi_endproc
	.p2align 6
