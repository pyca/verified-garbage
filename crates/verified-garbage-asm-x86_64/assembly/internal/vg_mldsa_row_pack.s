// The functions of `src/internal/vg_mldsa_row_pack.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_row_pack:
	.cfi_startproc
	mov r9, rcx
	mov eax, 8380417
	movq xmm15, rax
	pshufd xmm15, xmm15, 0
	mov eax, 4095
	movq xmm14, rax
	pshufd xmm14, xmm14, 0
	mov eax, 8191
	movq xmm12, rax
	pshufd xmm12, xmm12, 0
	mov eax, 67108865
	movq xmm11, rax
	pshufd xmm11, xmm11, 0
	mov eax, 536870913
	movq xmm10, rax
	pshufd xmm10, xmm10, 0
	mov ecx, 32
20:
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu xmm13, XMMWORD PTR [rsi]
	paddd xmm0, xmm13
	movdqu xmm1, XMMWORD PTR [rdi+16]
	movdqu xmm13, XMMWORD PTR [rsi+16]
	paddd xmm1, xmm13
	psubd xmm0, xmm15
	movdqa xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm15
	paddd xmm0, xmm2
	psubd xmm1, xmm15
	movdqa xmm2, xmm1
	psrad xmm2, 31
	pand xmm2, xmm15
	paddd xmm1, xmm2
	paddd xmm0, xmm14
	paddd xmm1, xmm14
	movdqa xmm5, xmm0
	pandn xmm5, xmm12
	movdqa xmm2, xmm1
	pandn xmm2, xmm12
	packssdw xmm5, xmm2
	pmaddwd xmm5, xmm10
	psrld xmm0, 13
	psrld xmm1, 13
	packssdw xmm0, xmm1
	pmaddwd xmm0, xmm11
	mov r8, rdx
	movdqa xmm1, xmm0
	psrlq xmm1, 32
	psllq xmm1, 20
	psllq xmm0, 32
	psrlq xmm0, 32
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq rax, xmm0
	mov r11, rax
	shl r11, 40
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 24
	mov WORD PTR [r8+8], ax
	mov r8, r9
	movdqa xmm1, xmm5
	psrlq xmm1, 32
	psllq xmm1, 26
	psllq xmm5, 32
	psrlq xmm5, 32
	por xmm5, xmm1
	movq r10, xmm5
	punpckhqdq xmm5, xmm5
	movq rax, xmm5
	mov r11, rax
	shl r11, 52
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 12
	mov DWORD PTR [r8+8], eax
	shr rax, 32
	mov BYTE PTR [r8+12], al
	add rdi, 32
	add rsi, 32
	add rdx, 10
	add r9, 13
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
