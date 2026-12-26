// The functions of `src/internal/vg_mldsa_hint_t0.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_hint_t0:
	.cfi_startproc
	mov rax, 67108863
	movq xmm4, rax
	pshufd xmm4, xmm4, 68
	movabs rax, 288230371856744448
	movq xmm5, rax
	pshufd xmm5, xmm5, 68
	movabs rax, 35180077129727
	movq xmm6, rax
	pshufd xmm6, xmm6, 68
	movabs rax, 2305561534773788672
	movq xmm7, rax
	pshufd xmm7, xmm7, 68
	mov eax, 536879104
	movq xmm8, rax
	pshufd xmm8, xmm8, 0
	lea r11, QWORD PTR [rsi+1376]
	mov r10d, 32
20:
	mov rax, QWORD PTR [rdi]
	movq xmm0, rax
	mov rax, QWORD PTR [rdi+5]
	shr rax, 12
	movq xmm1, rax
	punpcklqdq xmm0, xmm1
	movdqa xmm1, xmm0
	psllq xmm1, 6
	pand xmm0, xmm4
	pand xmm1, xmm5
	por xmm0, xmm1
	movdqa xmm1, xmm0
	psllq xmm1, 3
	pand xmm0, xmm6
	pand xmm1, xmm7
	por xmm0, xmm1
	movdqa xmm2, xmm8
	psubw xmm2, xmm0
	movdqu XMMWORD PTR [r11], xmm0
	movdqu XMMWORD PTR [r11+512], xmm2
	movdqu XMMWORD PTR [r11+1024], xmm0
	add rdi, 13
	add r11, 16
	sub r10, 1
	jne 20b
	mov rdi, rdx
	mov r10, rdi
	shl r10, 12
	mov rax, r10
	add rax, rcx
	movq xmm0, rax
	pshufd xmm0, xmm0, 0
	movdqu XMMWORD PTR [rsi+2912], xmm0
	sub rax, 1
	movq xmm0, rax
	pshufd xmm0, xmm0, 0
	movdqu XMMWORD PTR [rsi+3040], xmm0
	mov rax, r10
	sub rax, rcx
	add rax, 1
	movq xmm0, rax
	pshufd xmm0, xmm0, 0
	movdqu XMMWORD PTR [rsi+2976], xmm0
	mov eax, 4190208
	movq xmm0, rax
	pshufd xmm0, xmm0, 0
	movdqu XMMWORD PTR [rsi+3104], xmm0
	mov eax, 8380417
	movq xmm0, rax
	pshufd xmm0, xmm0, 0
	movdqu XMMWORD PTR [rsi+3168], xmm0
	mov eax, 1
	movq xmm12, rax
	pshufd xmm12, xmm12, 0
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	lea rdx, QWORD PTR [rsi+1376]
	mov ecx, 8
21:
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov r10, rdi
22:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov r11d, 7
	cmp r10, 7
	jb 23f
	jmp 24f
23:
	mov r11, r10
24:
	sub r10, r11
25:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rax
	add rax, rdx
	movdqu xmm13, XMMWORD PTR [rax]
	paddw xmm0, xmm13
	movdqu xmm13, XMMWORD PTR [rax+16]
	paddw xmm1, xmm13
	movdqu xmm13, XMMWORD PTR [rax+32]
	paddw xmm2, xmm13
	movdqu xmm13, XMMWORD PTR [rax+48]
	paddw xmm3, xmm13
	sub r11, 1
	jne 25b
	paddd xmm4, xmm0
	psrld xmm0, 16
	paddd xmm8, xmm0
	paddd xmm5, xmm1
	psrld xmm1, 16
	paddd xmm9, xmm1
	paddd xmm6, xmm2
	psrld xmm2, 16
	paddd xmm10, xmm2
	paddd xmm7, xmm3
	psrld xmm3, 16
	paddd xmm11, xmm3
	test r10, r10
	jne 22b
	mov rax, rdi
	shl rax, 2
	sub rsi, rax
	movdqa xmm1, xmm8
	pslld xmm1, 16
	psubd xmm4, xmm1
	movdqa xmm0, xmm4
	punpckldq xmm0, xmm8
	punpckhdq xmm4, xmm8
	movdqa xmm8, xmm4
	movdqa xmm4, xmm0
	movdqa xmm1, xmm9
	pslld xmm1, 16
	psubd xmm5, xmm1
	movdqa xmm0, xmm5
	punpckldq xmm0, xmm9
	punpckhdq xmm5, xmm9
	movdqa xmm9, xmm5
	movdqa xmm5, xmm0
	movdqa xmm1, xmm10
	pslld xmm1, 16
	psubd xmm6, xmm1
	movdqa xmm0, xmm6
	punpckldq xmm0, xmm10
	punpckhdq xmm6, xmm10
	movdqa xmm10, xmm6
	movdqa xmm6, xmm0
	movdqa xmm1, xmm11
	pslld xmm1, 16
	psubd xmm7, xmm1
	movdqa xmm0, xmm7
	punpckldq xmm0, xmm11
	punpckhdq xmm7, xmm11
	movdqa xmm11, xmm7
	movdqa xmm7, xmm0
	movdqu xmm0, XMMWORD PTR [r8]
	movdqu xmm1, XMMWORD PTR [r9]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm4
	psubd xmm4, xmm2
	por xmm14, xmm1
	por xmm14, xmm4
	movdqu XMMWORD PTR [r8], xmm0
	movdqu xmm0, XMMWORD PTR [r8+16]
	movdqu xmm1, XMMWORD PTR [r9+16]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm8
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm8
	psubd xmm8, xmm2
	por xmm14, xmm1
	por xmm14, xmm8
	movdqu XMMWORD PTR [r8+16], xmm0
	movdqu xmm0, XMMWORD PTR [r8+32]
	movdqu xmm1, XMMWORD PTR [r9+32]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm5
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm5
	psubd xmm5, xmm2
	por xmm14, xmm1
	por xmm14, xmm5
	movdqu XMMWORD PTR [r8+32], xmm0
	movdqu xmm0, XMMWORD PTR [r8+48]
	movdqu xmm1, XMMWORD PTR [r9+48]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm9
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm9
	psubd xmm9, xmm2
	por xmm14, xmm1
	por xmm14, xmm9
	movdqu XMMWORD PTR [r8+48], xmm0
	movdqu xmm0, XMMWORD PTR [r8+64]
	movdqu xmm1, XMMWORD PTR [r9+64]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm6
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm6
	psubd xmm6, xmm2
	por xmm14, xmm1
	por xmm14, xmm6
	movdqu XMMWORD PTR [r8+64], xmm0
	movdqu xmm0, XMMWORD PTR [r8+80]
	movdqu xmm1, XMMWORD PTR [r9+80]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm10
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm10
	psubd xmm10, xmm2
	por xmm14, xmm1
	por xmm14, xmm10
	movdqu XMMWORD PTR [r8+80], xmm0
	movdqu xmm0, XMMWORD PTR [r8+96]
	movdqu xmm1, XMMWORD PTR [r9+96]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm7
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm7
	psubd xmm7, xmm2
	por xmm14, xmm1
	por xmm14, xmm7
	movdqu XMMWORD PTR [r8+96], xmm0
	movdqu xmm0, XMMWORD PTR [r8+112]
	movdqu xmm1, XMMWORD PTR [r9+112]
	movdqu xmm2, XMMWORD PTR [rsi+3104]
	movdqu xmm3, XMMWORD PTR [rsi+3168]
	pxor xmm1, xmm0
	psubd xmm1, xmm12
	psrld xmm1, 31
	psubd xmm2, xmm0
	psrad xmm2, 31
	pand xmm2, xmm3
	psubd xmm0, xmm2
	paddd xmm0, xmm11
	movdqu xmm3, XMMWORD PTR [rsi+2912]
	movdqu xmm2, XMMWORD PTR [rsi+2976]
	psubd xmm3, xmm0
	paddd xmm0, xmm1
	psubd xmm0, xmm2
	por xmm0, xmm3
	psrld xmm0, 31
	paddd xmm15, xmm0
	movdqu xmm1, XMMWORD PTR [rsi+3040]
	psubd xmm1, xmm11
	psubd xmm11, xmm2
	por xmm14, xmm1
	por xmm14, xmm11
	movdqu XMMWORD PTR [r8+112], xmm0
	add r8, 128
	add r9, 128
	add rdx, 64
	sub rcx, 1
	jne 21b
	pshufd xmm0, xmm14, 238
	por xmm14, xmm0
	pshufd xmm0, xmm15, 238
	paddd xmm15, xmm0
	movq rax, xmm15
	mov rdx, rax
	shr rdx, 32
	add eax, edx
	movq rdx, xmm14
	mov rcx, rdx
	shr rcx, 32
	or edx, ecx
	shr edx, 31
	xor edx, 1
	shl rdx, 32
	or rax, rdx
	ret
	.cfi_endproc
	.p2align 6
