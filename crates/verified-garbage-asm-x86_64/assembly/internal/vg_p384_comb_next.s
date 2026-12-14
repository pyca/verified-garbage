// The functions of `src/internal/vg_p384_comb_next.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_next:
	.cfi_startproc
	.cfi_undefined 3
	mov QWORD PTR [rdi+2024], rbx
	mov rax, rbx
	sub rax, 1
	adc rax, 0
	mov rbx, rax
	mov rax, rbx
	mov ecx, 6
	mul rcx
	mov rcx, rax
	xor eax, eax
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2228]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2227]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2226]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2225]
	add rax, rdx
	add rax, rax
	movzx edx, BYTE PTR [rdi+rcx*1+2224]
	add rax, rdx
	movzx edx, BYTE PTR [rdi+rcx*1+2229]
	sub rdx, 1
	and rdx, 31
	xor rax, rdx
	add rax, 1
	mov r8, rax
	mov rax, rbx
	sub rax, 16
	cmovb rax, rbx
	mov rcx, rax
	sub rax, 16
	cmovb rax, rcx
	mov rcx, rax
	sub rax, 16
	cmovb rax, rcx
	mov ecx, 3072
	mul rcx
	lea rdx, {VG_P384_HCOMB64}
	add rdx, rax
	mov QWORD PTR [rdi+2000], rdx
	mov eax, 1
	movq xmm12, rax
	mov eax, 2
	movq xmm13, rax
	pshufd xmm14, xmm13, 0
	punpckldq xmm12, xmm13
	pshufd xmm12, xmm12, 80
	movdqu XMMWORD PTR [rdi+2008], xmm12
	movq xmm15, r8
	pshufd xmm15, xmm15, 0
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov rbx, QWORD PTR [rdi+2024]
	ret
	.cfi_endproc
	.p2align 6
