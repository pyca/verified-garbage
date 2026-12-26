// The functions of `src/internal/vg_mldsa_use_hint_pack.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_use_hint_pack:
	.cfi_startproc
	mov edx, edx
	cmp edx, 261888
	mov r8, rcx
	je 20f
	mov eax, 95487
	movq xmm8, rax
	pshufd xmm8, xmm8, 0
	mov eax, 1477859350
	movq xmm9, rax
	pshufd xmm9, xmm9, 0
	mov eax, 2883628
	movq xmm10, rax
	pshufd xmm10, xmm10, 0
	mov eax, 4194305
	movq xmm11, rax
	pshufd xmm11, xmm11, 0
	mov eax, 268435457
	movq xmm12, rax
	pshufd xmm12, xmm12, 0
	mov eax, 48759528
	movq xmm14, rax
	pshufd xmm14, xmm14, 0
	mov eax, 24379764
	movq xmm15, rax
	pshufd xmm15, xmm15, 0
	mov ecx, 8
22:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+32]
	movdqu xmm2, XMMWORD PTR [rdi]
	movdqu xmm3, XMMWORD PTR [rdi+32]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 8
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	movdqa xmm1, xmm0
	psraw xmm1, 15
	pand xmm1, xmm10
	paddw xmm0, xmm1
	movdqa xmm1, xmm0
	psubw xmm1, xmm10
	psraw xmm1, 15
	pand xmm0, xmm1
	pmaddwd xmm0, xmm11
	movdqa xmm4, xmm0
	movdqu xmm0, XMMWORD PTR [rsi+64]
	movdqu xmm1, XMMWORD PTR [rsi+96]
	movdqu xmm2, XMMWORD PTR [rdi+64]
	movdqu xmm3, XMMWORD PTR [rdi+96]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 8
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	movdqa xmm1, xmm0
	psraw xmm1, 15
	pand xmm1, xmm10
	paddw xmm0, xmm1
	movdqa xmm1, xmm0
	psubw xmm1, xmm10
	psraw xmm1, 15
	pand xmm0, xmm1
	pmaddwd xmm0, xmm11
	packssdw xmm4, xmm0
	pmaddwd xmm4, xmm12
	movdqa xmm5, xmm4
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu xmm1, XMMWORD PTR [rsi+48]
	movdqu xmm2, XMMWORD PTR [rdi+16]
	movdqu xmm3, XMMWORD PTR [rdi+48]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 8
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	movdqa xmm1, xmm0
	psraw xmm1, 15
	pand xmm1, xmm10
	paddw xmm0, xmm1
	movdqa xmm1, xmm0
	psubw xmm1, xmm10
	psraw xmm1, 15
	pand xmm0, xmm1
	pmaddwd xmm0, xmm11
	movdqa xmm4, xmm0
	movdqu xmm0, XMMWORD PTR [rsi+80]
	movdqu xmm1, XMMWORD PTR [rsi+112]
	movdqu xmm2, XMMWORD PTR [rdi+80]
	movdqu xmm3, XMMWORD PTR [rdi+112]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 8
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	movdqa xmm1, xmm0
	psraw xmm1, 15
	pand xmm1, xmm10
	paddw xmm0, xmm1
	movdqa xmm1, xmm0
	psubw xmm1, xmm10
	psraw xmm1, 15
	pand xmm0, xmm1
	pmaddwd xmm0, xmm11
	packssdw xmm4, xmm0
	pmaddwd xmm4, xmm12
	pslld xmm5, 8
	movdqa xmm0, xmm5
	punpckldq xmm0, xmm4
	punpckhdq xmm5, xmm4
	psrlq xmm0, 8
	psrlq xmm5, 8
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq rax, xmm0
	mov r11, rax
	shl r11, 48
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 16
	mov DWORD PTR [r8+8], eax
	add r8, 12
	movq r10, xmm5
	punpckhqdq xmm5, xmm5
	movq rax, xmm5
	mov r11, rax
	shl r11, 48
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 16
	mov DWORD PTR [r8+8], eax
	add r8, 12
	add rdi, 128
	add rsi, 128
	sub rcx, 1
	jne 22b
	jmp 21f
20:
	mov eax, 262143
	movq xmm8, rax
	pshufd xmm8, xmm8, 0
	mov eax, 1074806800
	movq xmm9, rax
	pshufd xmm9, xmm9, 0
	mov eax, 983055
	movq xmm10, rax
	pshufd xmm10, xmm10, 0
	mov eax, 1048577
	movq xmm11, rax
	pshufd xmm11, xmm11, 0
	mov eax, 16777217
	movq xmm12, rax
	pshufd xmm12, xmm12, 0
	mov eax, 134088702
	movq xmm14, rax
	pshufd xmm14, xmm14, 0
	mov eax, 67044351
	movq xmm15, rax
	pshufd xmm15, xmm15, 0
	mov ecx, 8
23:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+32]
	movdqu xmm2, XMMWORD PTR [rdi]
	movdqu xmm3, XMMWORD PTR [rdi+32]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 9
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	pand xmm0, xmm10
	pmaddwd xmm0, xmm11
	movdqa xmm4, xmm0
	movdqu xmm0, XMMWORD PTR [rsi+64]
	movdqu xmm1, XMMWORD PTR [rsi+96]
	movdqu xmm2, XMMWORD PTR [rdi+64]
	movdqu xmm3, XMMWORD PTR [rdi+96]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 9
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	pand xmm0, xmm10
	pmaddwd xmm0, xmm11
	packssdw xmm4, xmm0
	pmaddwd xmm4, xmm12
	movdqa xmm5, xmm4
	movdqu xmm0, XMMWORD PTR [rsi+16]
	movdqu xmm1, XMMWORD PTR [rsi+48]
	movdqu xmm2, XMMWORD PTR [rdi+16]
	movdqu xmm3, XMMWORD PTR [rdi+48]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 9
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	pand xmm0, xmm10
	pmaddwd xmm0, xmm11
	movdqa xmm4, xmm0
	movdqu xmm0, XMMWORD PTR [rsi+80]
	movdqu xmm1, XMMWORD PTR [rsi+112]
	movdqu xmm2, XMMWORD PTR [rdi+80]
	movdqu xmm3, XMMWORD PTR [rdi+112]
	paddd xmm0, xmm8
	paddd xmm1, xmm8
	psrld xmm0, 8
	psrld xmm1, 8
	packssdw xmm0, xmm1
	packssdw xmm2, xmm3
	movdqa xmm1, xmm0
	pmulhw xmm0, xmm9
	psrlw xmm0, 9
	movdqa xmm3, xmm0
	pmullw xmm3, xmm14
	paddw xmm3, xmm15
	psubw xmm3, xmm1
	psraw xmm3, 15
	pand xmm3, xmm2
	paddw xmm3, xmm3
	psubw xmm0, xmm2
	paddw xmm0, xmm3
	pand xmm0, xmm10
	pmaddwd xmm0, xmm11
	packssdw xmm4, xmm0
	pmaddwd xmm4, xmm12
	pslld xmm4, 16
	por xmm4, xmm5
	movdqu XMMWORD PTR [r8], xmm4
	add r8, 16
	add rdi, 128
	add rsi, 128
	sub rcx, 1
	jne 23b
21:
	ret
	.cfi_endproc
	.p2align 6
