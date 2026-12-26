// The functions of `src/internal/vg_mldsa_bit_pack.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_pack:
	.cfi_startproc
	mov edx, edx
	mov r8, rcx
	cmp edx, 2
	je 20f
	cmp edx, 4
	je 22f
	cmp edx, 4096
	je 24f
	cmp edx, 131072
	je 26f
	mov ecx, 128
28:
	mov r10d, 0
	mov eax, 524288
	sub eax, DWORD PTR [rdi]
	sbb r11d, r11d
	and r11d, 8380417
	add eax, r11d
	add r10, rax
	mov BYTE PTR [r8], r10b
	shr r10, 8
	mov BYTE PTR [r8+1], r10b
	shr r10, 8
	mov eax, 524288
	sub eax, DWORD PTR [rdi+4]
	sbb r11d, r11d
	and r11d, 8380417
	add eax, r11d
	ror rax, 60
	add r10, rax
	mov BYTE PTR [r8+2], r10b
	shr r10, 8
	mov BYTE PTR [r8+3], r10b
	shr r10, 8
	mov BYTE PTR [r8+4], r10b
	shr r10, 8
	add rdi, 8
	add r8, 5
	sub rcx, 1
	jne 28b
	jmp 27f
26:
	mov ecx, 64
29:
	mov r10d, 0
	mov eax, 131072
	sub eax, DWORD PTR [rdi]
	sbb r11d, r11d
	and r11d, 8380417
	add eax, r11d
	add r10, rax
	mov BYTE PTR [r8], r10b
	shr r10, 8
	mov BYTE PTR [r8+1], r10b
	shr r10, 8
	mov eax, 131072
	sub eax, DWORD PTR [rdi+4]
	sbb r11d, r11d
	and r11d, 8380417
	add eax, r11d
	ror rax, 62
	add r10, rax
	mov BYTE PTR [r8+2], r10b
	shr r10, 8
	mov BYTE PTR [r8+3], r10b
	shr r10, 8
	mov eax, 131072
	sub eax, DWORD PTR [rdi+8]
	sbb r11d, r11d
	and r11d, 8380417
	add eax, r11d
	ror rax, 60
	add r10, rax
	mov BYTE PTR [r8+4], r10b
	shr r10, 8
	mov BYTE PTR [r8+5], r10b
	shr r10, 8
	mov eax, 131072
	sub eax, DWORD PTR [rdi+12]
	sbb r11d, r11d
	and r11d, 8380417
	add eax, r11d
	ror rax, 58
	add r10, rax
	mov BYTE PTR [r8+6], r10b
	shr r10, 8
	mov BYTE PTR [r8+7], r10b
	shr r10, 8
	mov BYTE PTR [r8+8], r10b
	shr r10, 8
	add rdi, 16
	add r8, 9
	sub rcx, 1
	jne 29b
27:
	jmp 25f
24:
	mov eax, 4096
	movq xmm4, rax
	pshufd xmm4, xmm4, 0
	mov eax, 8380417
	movq xmm5, rax
	pshufd xmm5, xmm5, 0
	mov ecx, 32
210:
	movdqa xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [rdi]
	psubd xmm0, xmm1
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm5
	paddd xmm0, xmm1
	movdqa xmm1, xmm0
	psrlq xmm1, 19
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov r10d, r10d
	mov r11d, r11d
	shl r11, 26
	add r10, r11
	movdqa xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [rdi+16]
	psubd xmm0, xmm1
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm5
	paddd xmm0, xmm1
	movdqa xmm1, xmm0
	psrlq xmm1, 19
	por xmm0, xmm1
	movq rax, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov eax, eax
	mov r11d, r11d
	shl r11, 26
	add rax, r11
	mov r11, rax
	shl r11, 52
	add r10, r11
	mov QWORD PTR [r8], r10
	shr rax, 12
	mov DWORD PTR [r8+8], eax
	shr rax, 32
	mov BYTE PTR [r8+12], al
	add rdi, 32
	add r8, 13
	sub rcx, 1
	jne 210b
25:
	jmp 23f
22:
	mov eax, 4
	movq xmm4, rax
	pshufd xmm4, xmm4, 0
	mov eax, 8380417
	movq xmm5, rax
	pshufd xmm5, xmm5, 0
	mov ecx, 32
211:
	movdqa xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [rdi]
	psubd xmm0, xmm1
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm5
	paddd xmm0, xmm1
	movdqa xmm1, xmm0
	psrlq xmm1, 28
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov r10d, r10d
	mov r11d, r11d
	shl r11, 8
	add r10, r11
	movdqa xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [rdi+16]
	psubd xmm0, xmm1
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm5
	paddd xmm0, xmm1
	movdqa xmm1, xmm0
	psrlq xmm1, 28
	por xmm0, xmm1
	movq rax, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov eax, eax
	mov r11d, r11d
	shl r11, 8
	add rax, r11
	shl rax, 16
	add r10, rax
	mov DWORD PTR [r8], r10d
	add rdi, 32
	add r8, 4
	sub rcx, 1
	jne 211b
23:
	jmp 21f
20:
	mov eax, 2
	movq xmm4, rax
	pshufd xmm4, xmm4, 0
	mov eax, 8380417
	movq xmm5, rax
	pshufd xmm5, xmm5, 0
	mov ecx, 32
212:
	movdqa xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [rdi]
	psubd xmm0, xmm1
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm5
	paddd xmm0, xmm1
	movdqa xmm1, xmm0
	psrlq xmm1, 29
	por xmm0, xmm1
	movq r10, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov r10d, r10d
	mov r11d, r11d
	shl r11, 6
	add r10, r11
	movdqa xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [rdi+16]
	psubd xmm0, xmm1
	movdqa xmm1, xmm0
	psrad xmm1, 31
	pand xmm1, xmm5
	paddd xmm0, xmm1
	movdqa xmm1, xmm0
	psrlq xmm1, 29
	por xmm0, xmm1
	movq rax, xmm0
	punpckhqdq xmm0, xmm0
	movq r11, xmm0
	mov eax, eax
	mov r11d, r11d
	shl r11, 6
	add rax, r11
	shl rax, 12
	add r10, rax
	mov WORD PTR [r8], r10w
	shr r10, 16
	mov BYTE PTR [r8+2], r10b
	add rdi, 32
	add r8, 3
	sub rcx, 1
	jne 212b
21:
	ret
	.cfi_endproc
	.p2align 6
