// The functions of `src/internal/vg_p384_comb_select.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb_select:
	mov rax, rbx
	mov ecx, 6144
	mul rcx
	lea rdx, {VG_P384_COMB}
	add rdx, rax
	movq xmm13, r8
	pshufd xmm13, xmm13, 0
	mov ecx, 1
	movq xmm12, rcx
	pshufd xmm12, xmm12, 0
	movdqa xmm11, xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	mov ecx, 64
20:
	movdqa xmm15, xmm11
	pcmpeqd xmm15, xmm13
	paddd xmm11, xmm12
	movdqu xmm14, XMMWORD PTR [rdx]
	pand xmm14, xmm15
	por xmm0, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+16]
	pand xmm14, xmm15
	por xmm1, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+32]
	pand xmm14, xmm15
	por xmm2, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+48]
	pand xmm14, xmm15
	por xmm3, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+64]
	pand xmm14, xmm15
	por xmm4, xmm14
	movdqu xmm14, XMMWORD PTR [rdx+80]
	pand xmm14, xmm15
	por xmm5, xmm14
	add rdx, 96
	sub rcx, 1
	jne 20b
	movdqu XMMWORD PTR [rdi+1024], xmm0
	movdqu XMMWORD PTR [rdi+1040], xmm1
	movdqu XMMWORD PTR [rdi+1056], xmm2
	movdqu XMMWORD PTR [rdi+1072], xmm3
	movdqu XMMWORD PTR [rdi+1088], xmm4
	movdqu XMMWORD PTR [rdi+1104], xmm5
	mov rcx, r8
	cmp rcx, 1
	sbb rcx, rcx
	movabs rax, -4294967295
	and rax, rcx
	or rax, QWORD PTR [rdi+1072]
	mov QWORD PTR [rdi+1072], rax
	mov eax, -1
	and rax, rcx
	or rax, QWORD PTR [rdi+1080]
	mov QWORD PTR [rdi+1080], rax
	mov eax, 1
	and rax, rcx
	or rax, QWORD PTR [rdi+1088]
	mov QWORD PTR [rdi+1088], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1096]
	mov QWORD PTR [rdi+1096], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1104]
	mov QWORD PTR [rdi+1104], rax
	xor eax, eax
	and rax, rcx
	or rax, QWORD PTR [rdi+1112]
	mov QWORD PTR [rdi+1112], rax
	xor rcx, -1
	movabs rax, -4294967295
	and rax, rcx
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	and rax, rcx
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	and rax, rcx
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1144], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1152], rax
	xor eax, eax
	and rax, rcx
	mov QWORD PTR [rdi+1160], rax
	ret
	.p2align 6
