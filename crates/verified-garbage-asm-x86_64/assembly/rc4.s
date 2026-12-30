// The functions of `src/rc4.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc4_init:
	mov rax, rsi
	sub rax, 1
	cmp rax, 256
	jae 20f
	mov rax, rdi
	mov rdi, rdx
	mov rdx, rsi
	mov rsi, rax
	xor ecx, ecx
22:
	mov BYTE PTR [rdi+rcx*1], cl
	add rcx, 1
	cmp rcx, 256
	jne 22b
	xor ecx, ecx
	xor r8d, r8d
	xor r9d, r9d
23:
	movzx r10d, BYTE PTR [rdi+rcx*1]
	add r9, r10
	movzx r10d, BYTE PTR [rsi+r8*1]
	add r9, r10
	and r9, 255
	movzx r11d, BYTE PTR [rdi+rcx*1]
	imul r10d, r11d, 16843009
	movq xmm6, r10
	pshufd xmm6, xmm6, 0
	imul r10d, r9d, 16843009
	movq xmm1, r10
	pshufd xmm1, xmm1, 0
	movabs r10, 506097522914230528
	movq xmm0, r10
	movabs r10, 1084818905618843912
	movq xmm2, r10
	punpcklqdq xmm0, xmm2
	mov r10d, 269488144
	movq xmm2, r10
	pshufd xmm2, xmm2, 0
	pxor xmm3, xmm3
	xor r10d, r10d
24:
	movdqa xmm4, xmm0
	pcmpeqb xmm4, xmm1
	movdqu xmm5, XMMWORD PTR [rdi+r10*1]
	movdqa xmm7, xmm5
	pxor xmm7, xmm6
	pand xmm4, xmm7
	pxor xmm5, xmm4
	movdqu XMMWORD PTR [rdi+r10*1], xmm5
	por xmm3, xmm4
	paddb xmm0, xmm2
	add r10, 16
	cmp r10, 256
	jne 24b
	pxor xmm4, xmm4
	psadbw xmm3, xmm4
	pshufd xmm4, xmm3, 238
	por xmm3, xmm4
	movq rax, xmm3
	xor rax, r11
	mov BYTE PTR [rdi+rcx*1], al
	add r8, 1
	xor r10d, r10d
	cmp r8, rdx
	sbb r10, r10
	and r8, r10
	add rcx, 1
	cmp rcx, 256
	jne 23b
	xor eax, eax
	mov BYTE PTR [rdi+256], al
	mov BYTE PTR [rdi+257], al
	jmp 21f
20:
	mov rax, 1
21:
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
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.p2align 6

vg_rc4_apply:
	movzx ecx, BYTE PTR [rdi+256]
	movzx r8d, BYTE PTR [rdi+257]
	test rdx, rdx
	je 20f
21:
	add rcx, 1
	and rcx, 255
	movzx r10d, BYTE PTR [rdi+rcx*1]
	add r8, r10
	and r8, 255
	mov r9, r8
	movzx r11d, BYTE PTR [rdi+rcx*1]
	imul r10d, r11d, 16843009
	movq xmm6, r10
	pshufd xmm6, xmm6, 0
	imul r10d, r9d, 16843009
	movq xmm1, r10
	pshufd xmm1, xmm1, 0
	movabs r10, 506097522914230528
	movq xmm0, r10
	movabs r10, 1084818905618843912
	movq xmm2, r10
	punpcklqdq xmm0, xmm2
	mov r10d, 269488144
	movq xmm2, r10
	pshufd xmm2, xmm2, 0
	pxor xmm3, xmm3
	xor r10d, r10d
22:
	movdqa xmm4, xmm0
	pcmpeqb xmm4, xmm1
	movdqu xmm5, XMMWORD PTR [rdi+r10*1]
	movdqa xmm7, xmm5
	pxor xmm7, xmm6
	pand xmm4, xmm7
	pxor xmm5, xmm4
	movdqu XMMWORD PTR [rdi+r10*1], xmm5
	por xmm3, xmm4
	paddb xmm0, xmm2
	add r10, 16
	cmp r10, 256
	jne 22b
	pxor xmm4, xmm4
	psadbw xmm3, xmm4
	pshufd xmm4, xmm3, 238
	por xmm3, xmm4
	movq rax, xmm3
	xor rax, r11
	movzx r10d, BYTE PTR [rdi+rcx*1]
	mov BYTE PTR [rdi+rcx*1], al
	add rax, r10
	and rax, 255
	mov r9, rax
	imul r10d, r9d, 16843009
	movq xmm1, r10
	pshufd xmm1, xmm1, 0
	movabs r10, 506097522914230528
	movq xmm0, r10
	movabs r10, 1084818905618843912
	movq xmm2, r10
	punpcklqdq xmm0, xmm2
	mov r10d, 269488144
	movq xmm2, r10
	pshufd xmm2, xmm2, 0
	pxor xmm3, xmm3
	xor r10d, r10d
23:
	movdqa xmm4, xmm0
	pcmpeqb xmm4, xmm1
	movdqu xmm5, XMMWORD PTR [rdi+r10*1]
	pand xmm4, xmm5
	por xmm3, xmm4
	paddb xmm0, xmm2
	add r10, 16
	cmp r10, 256
	jne 23b
	pxor xmm4, xmm4
	psadbw xmm3, xmm4
	pshufd xmm4, xmm3, 238
	por xmm3, xmm4
	movq rax, xmm3
	movzx r10d, BYTE PTR [rsi]
	xor r10, rax
	mov BYTE PTR [rsi], r10b
	add rsi, 1
	sub rdx, 1
	jne 21b
	mov BYTE PTR [rdi+256], cl
	mov BYTE PTR [rdi+257], r8b
20:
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
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.p2align 6
