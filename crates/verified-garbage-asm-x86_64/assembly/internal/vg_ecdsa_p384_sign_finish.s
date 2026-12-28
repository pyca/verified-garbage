// The functions of `src/internal/vg_ecdsa_p384_sign_finish.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_finish:
	mov rdx, QWORD PTR [rdi+2128]
	or rdx, QWORD PTR [rdi+2136]
	or rdx, QWORD PTR [rdi+2144]
	or rdx, QWORD PTR [rdi+2152]
	or rdx, QWORD PTR [rdi+2160]
	or rdx, QWORD PTR [rdi+2168]
	xor ecx, ecx
	sub rcx, rdx
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+2176]
	and rax, rdx
	mov QWORD PTR [rdi+2176], rax
	movq rsi, xmm10
	mov rcx, QWORD PTR [rdi+2176]
	mov rax, QWORD PTR [rdi+1792]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rdi+1800]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rdi+1808]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rdi+1816]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rdi+1824]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rdi+1832]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+2128]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [rdi+2136]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+80], rax
	mov rax, QWORD PTR [rdi+2144]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+72], rax
	mov rax, QWORD PTR [rdi+2152]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+64], rax
	mov rax, QWORD PTR [rdi+2160]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [rdi+2168]
	and rax, rcx
	bswap rax
	mov QWORD PTR [rsi+48], rax
	mov rax, rcx
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	ret
	.p2align 6
