// The functions of `src/internal/vg_mldsa_windows.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_windows:
	.cfi_startproc
	movabs r8, 72340172838076673
	movq xmm3, r8
	movabs r8, 72624976668147840
	mov r9d, 256
	mov ecx, 4
20:
	mov r10d, 8
21:
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu xmm1, XMMWORD PTR [rdi+16]
	packssdw xmm0, xmm1
	packsswb xmm0, xmm0
	pand xmm0, xmm3
	movq rdx, xmm0
	imul rdx, r8
	shr rdx, 56
	shr rax, 8
	shl rdx, 56
	or rax, rdx
	add rdi, 32
	sub r10, 1
	jne 21b
	sub rdi, 256
	test rax, rax
	je 22f
23:
	bsf r11, rax
	mov edx, DWORD PTR [rdi+r11*4]
	shr rdx, 14
	and rdx, 256
	add rdx, r9
	sub rdx, r11
	mov DWORD PTR [rsi], edx
	add rsi, 4
	lea rdx, QWORD PTR [rax-1]
	and rax, rdx
	jne 23b
22:
	add rdi, 256
	sub r9, 64
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
