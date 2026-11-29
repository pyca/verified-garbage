// The functions of `src/internal/vg_chacha20_poly1305_xor_last.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_xor_last:
	test rdx, rdx
	mov ecx, 0
	mov rax, rdx
	shr rax, 5
	je 20f
22:
	vmovdqu ymm0, YMMWORD PTR [rbx+rcx*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1]
	vpxor ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rbx+rcx*1], ymm0
	add rcx, 32
	sub rax, 1
	jne 22b
	jmp 21f
20:
21:
	mov rdi, rbx
	add rdi, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 23f
25:
	mov r8, QWORD PTR [rdi+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 25b
	jmp 24f
23:
24:
	cmp rcx, rdx
	je 26f
28:
	movzx eax, BYTE PTR [rdi+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 28b
	jmp 27f
26:
27:
	vzeroupper
	mov rcx, r9
	mov edx, 0
	ret
	.p2align 6
