// The functions of `src/internal/vg_cast5_mode_decrypt.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_mode_decrypt:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	movq rcx, xmm15
	mov r8, r9
	mov QWORD PTR [r8+24], r12
	mov QWORD PTR [r8+32], r13
	mov rdx, r9
	add rdx, 16
	mov rdi, r9
	add rdi, 40
	mov ebx, DWORD PTR [rdx]
	bswap ebx
	mov r15d, DWORD PTR [rdx+4]
	bswap r15d
	mov r12, rsi
	shl r12, 2
	add r12, rdi
	sub r12, 4
	mov r13, rsi
	shr r13, 2
	add r13, 1
	cmp rsi, 16
	je 20f
	jmp 21f
20:
	mov eax, DWORD PTR [r12]
	add eax, r15d
	mov r9d, DWORD PTR [r12+64]
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 31
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 30
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 28
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 24
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 16
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	mov r9d, eax
	and r9d, 255
	mov r14d, eax
	shr r14d, 8
	and r14d, 255
	shl r14, 32
	or r9, r14
	movq xmm0, r9
	mov r9d, eax
	shr r9d, 16
	and r9d, 255
	mov r14d, eax
	shr r14d, 24
	shl r14, 32
	or r9, r14
	movq xmm4, r9
	punpcklqdq xmm0, xmm4
	lea r10, {VG_CAST5_S1234}
	mov r11d, 64
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pcmpeqd xmm3, xmm3
	psrld xmm3, 31
	movdqa xmm4, xmm0
	pand xmm4, xmm3
	pxor xmm6, xmm6
	psubd xmm6, xmm4
	movdqa xmm4, xmm0
	psrld xmm4, 1
	pand xmm4, xmm3
	pxor xmm7, xmm7
	psubd xmm7, xmm4
	movdqa xmm8, xmm0
	psrld xmm8, 2
22:
	movdqu xmm4, XMMWORD PTR [r10]
	movdqu xmm5, XMMWORD PTR [r10+16]
	pxor xmm5, xmm4
	pand xmm5, xmm6
	pxor xmm4, xmm5
	movdqu xmm9, XMMWORD PTR [r10+32]
	movdqu xmm5, XMMWORD PTR [r10+48]
	pxor xmm5, xmm9
	pand xmm5, xmm6
	pxor xmm9, xmm5
	pxor xmm9, xmm4
	pand xmm9, xmm7
	pxor xmm4, xmm9
	movdqa xmm5, xmm8
	pcmpeqd xmm5, xmm2
	pand xmm4, xmm5
	por xmm1, xmm4
	paddd xmm2, xmm3
	add r10, 64
	sub r11, 1
	jne 22b
	movdqu XMMWORD PTR [r8], xmm1
	mov eax, DWORD PTR [r8+12]
	xor eax, DWORD PTR [r8+8]
	sub eax, DWORD PTR [r8+4]
	add eax, DWORD PTR [r8]
	xor eax, ebx
	mov ebx, r15d
	mov r15d, eax
	sub r12, 4
21:
23:
	mov eax, DWORD PTR [r12]
	sub eax, r15d
	mov r9d, DWORD PTR [r12+64]
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 31
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 30
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 28
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 24
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 16
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	mov r9d, eax
	and r9d, 255
	mov r14d, eax
	shr r14d, 8
	and r14d, 255
	shl r14, 32
	or r9, r14
	movq xmm0, r9
	mov r9d, eax
	shr r9d, 16
	and r9d, 255
	mov r14d, eax
	shr r14d, 24
	shl r14, 32
	or r9, r14
	movq xmm4, r9
	punpcklqdq xmm0, xmm4
	lea r10, {VG_CAST5_S1234}
	mov r11d, 64
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pcmpeqd xmm3, xmm3
	psrld xmm3, 31
	movdqa xmm4, xmm0
	pand xmm4, xmm3
	pxor xmm6, xmm6
	psubd xmm6, xmm4
	movdqa xmm4, xmm0
	psrld xmm4, 1
	pand xmm4, xmm3
	pxor xmm7, xmm7
	psubd xmm7, xmm4
	movdqa xmm8, xmm0
	psrld xmm8, 2
24:
	movdqu xmm4, XMMWORD PTR [r10]
	movdqu xmm5, XMMWORD PTR [r10+16]
	pxor xmm5, xmm4
	pand xmm5, xmm6
	pxor xmm4, xmm5
	movdqu xmm9, XMMWORD PTR [r10+32]
	movdqu xmm5, XMMWORD PTR [r10+48]
	pxor xmm5, xmm9
	pand xmm5, xmm6
	pxor xmm9, xmm5
	pxor xmm9, xmm4
	pand xmm9, xmm7
	pxor xmm4, xmm9
	movdqa xmm5, xmm8
	pcmpeqd xmm5, xmm2
	pand xmm4, xmm5
	por xmm1, xmm4
	paddd xmm2, xmm3
	add r10, 64
	sub r11, 1
	jne 24b
	movdqu XMMWORD PTR [r8], xmm1
	mov eax, DWORD PTR [r8+12]
	add eax, DWORD PTR [r8+8]
	xor eax, DWORD PTR [r8+4]
	sub eax, DWORD PTR [r8]
	xor eax, ebx
	mov ebx, r15d
	mov r15d, eax
	sub r12, 4
	mov eax, DWORD PTR [r12]
	xor eax, r15d
	mov r9d, DWORD PTR [r12+64]
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 31
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 30
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 28
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 24
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 16
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	mov r9d, eax
	and r9d, 255
	mov r14d, eax
	shr r14d, 8
	and r14d, 255
	shl r14, 32
	or r9, r14
	movq xmm0, r9
	mov r9d, eax
	shr r9d, 16
	and r9d, 255
	mov r14d, eax
	shr r14d, 24
	shl r14, 32
	or r9, r14
	movq xmm4, r9
	punpcklqdq xmm0, xmm4
	lea r10, {VG_CAST5_S1234}
	mov r11d, 64
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pcmpeqd xmm3, xmm3
	psrld xmm3, 31
	movdqa xmm4, xmm0
	pand xmm4, xmm3
	pxor xmm6, xmm6
	psubd xmm6, xmm4
	movdqa xmm4, xmm0
	psrld xmm4, 1
	pand xmm4, xmm3
	pxor xmm7, xmm7
	psubd xmm7, xmm4
	movdqa xmm8, xmm0
	psrld xmm8, 2
25:
	movdqu xmm4, XMMWORD PTR [r10]
	movdqu xmm5, XMMWORD PTR [r10+16]
	pxor xmm5, xmm4
	pand xmm5, xmm6
	pxor xmm4, xmm5
	movdqu xmm9, XMMWORD PTR [r10+32]
	movdqu xmm5, XMMWORD PTR [r10+48]
	pxor xmm5, xmm9
	pand xmm5, xmm6
	pxor xmm9, xmm5
	pxor xmm9, xmm4
	pand xmm9, xmm7
	pxor xmm4, xmm9
	movdqa xmm5, xmm8
	pcmpeqd xmm5, xmm2
	pand xmm4, xmm5
	por xmm1, xmm4
	paddd xmm2, xmm3
	add r10, 64
	sub r11, 1
	jne 25b
	movdqu XMMWORD PTR [r8], xmm1
	mov eax, DWORD PTR [r8+12]
	sub eax, DWORD PTR [r8+8]
	add eax, DWORD PTR [r8+4]
	xor eax, DWORD PTR [r8]
	xor eax, ebx
	mov ebx, r15d
	mov r15d, eax
	sub r12, 4
	mov eax, DWORD PTR [r12]
	add eax, r15d
	mov r9d, DWORD PTR [r12+64]
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 31
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 30
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 28
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 24
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	shr r9d, 1
	mov r14d, r9d
	and r14d, 1
	sub r14d, 1
	mov r10d, eax
	ror r10d, 16
	xor eax, r10d
	and eax, r14d
	xor eax, r10d
	mov r9d, eax
	and r9d, 255
	mov r14d, eax
	shr r14d, 8
	and r14d, 255
	shl r14, 32
	or r9, r14
	movq xmm0, r9
	mov r9d, eax
	shr r9d, 16
	and r9d, 255
	mov r14d, eax
	shr r14d, 24
	shl r14, 32
	or r9, r14
	movq xmm4, r9
	punpcklqdq xmm0, xmm4
	lea r10, {VG_CAST5_S1234}
	mov r11d, 64
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pcmpeqd xmm3, xmm3
	psrld xmm3, 31
	movdqa xmm4, xmm0
	pand xmm4, xmm3
	pxor xmm6, xmm6
	psubd xmm6, xmm4
	movdqa xmm4, xmm0
	psrld xmm4, 1
	pand xmm4, xmm3
	pxor xmm7, xmm7
	psubd xmm7, xmm4
	movdqa xmm8, xmm0
	psrld xmm8, 2
26:
	movdqu xmm4, XMMWORD PTR [r10]
	movdqu xmm5, XMMWORD PTR [r10+16]
	pxor xmm5, xmm4
	pand xmm5, xmm6
	pxor xmm4, xmm5
	movdqu xmm9, XMMWORD PTR [r10+32]
	movdqu xmm5, XMMWORD PTR [r10+48]
	pxor xmm5, xmm9
	pand xmm5, xmm6
	pxor xmm9, xmm5
	pxor xmm9, xmm4
	pand xmm9, xmm7
	pxor xmm4, xmm9
	movdqa xmm5, xmm8
	pcmpeqd xmm5, xmm2
	pand xmm4, xmm5
	por xmm1, xmm4
	paddd xmm2, xmm3
	add r10, 64
	sub r11, 1
	jne 26b
	movdqu XMMWORD PTR [r8], xmm1
	mov eax, DWORD PTR [r8+12]
	xor eax, DWORD PTR [r8+8]
	sub eax, DWORD PTR [r8+4]
	add eax, DWORD PTR [r8]
	xor eax, ebx
	mov ebx, r15d
	mov r15d, eax
	sub r12, 4
	sub r13, 1
	jne 23b
	bswap r15d
	mov DWORD PTR [rdx], r15d
	bswap ebx
	mov DWORD PTR [rdx+4], ebx
	add rdx, 8
	sub rcx, 1
	mov r12, QWORD PTR [r8+24]
	mov r13, QWORD PTR [r8+32]
	mov r9, r8
	add rcx, 1
	movq xmm15, rcx
	ret
	.cfi_endproc
	.p2align 6
