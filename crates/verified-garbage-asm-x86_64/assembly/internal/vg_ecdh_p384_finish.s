// The functions of `src/internal/vg_ecdh_p384_finish.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p384_finish:
	mov rdx, QWORD PTR [rdi+1600]
	sub rdx, QWORD PTR [rdi+112]
	mov rdx, QWORD PTR [rdi+1608]
	sbb rdx, QWORD PTR [rdi+120]
	mov rdx, QWORD PTR [rdi+1616]
	sbb rdx, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+1624]
	sbb rdx, QWORD PTR [rdi+136]
	mov rdx, QWORD PTR [rdi+1632]
	sbb rdx, QWORD PTR [rdi+144]
	mov rdx, QWORD PTR [rdi+1640]
	sbb rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	mov rdx, QWORD PTR [rdi+1600]
	or rdx, QWORD PTR [rdi+1608]
	or rdx, QWORD PTR [rdi+1616]
	or rdx, QWORD PTR [rdi+1624]
	or rdx, QWORD PTR [rdi+1632]
	or rdx, QWORD PTR [rdi+1640]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	and rdx, rax
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	mov rdx, QWORD PTR [rdi+832]
	or rdx, QWORD PTR [rdi+840]
	or rdx, QWORD PTR [rdi+848]
	or rdx, QWORD PTR [rdi+856]
	or rdx, QWORD PTR [rdi+864]
	or rdx, QWORD PTR [rdi+872]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1744]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1752]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1760]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1768]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1776]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1784]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
