// The functions of `src/internal/vg_mldsa_add_windows.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_add_windows:
	.cfi_startproc
	movq xmm14, r9
	pshufd xmm14, xmm14, 0
	mov eax, 8380417
	movq xmm15, rax
	pshufd xmm15, xmm15, 0
	mov eax, 16711935
	movq xmm12, rax
	pshufd xmm12, xmm12, 0
	mov r9d, 4
20:
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	mov r10, rcx
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov r11, r8
	cmp r10, r8
	jb 22f
	jmp 23f
22:
	mov r11, r10
23:
	sub r10, r11
24:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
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
	jne 24b
	movdqa xmm13, xmm0
	pand xmm13, xmm12
	paddw xmm4, xmm13
	psrlw xmm0, 8
	paddw xmm8, xmm0
	movdqa xmm13, xmm1
	pand xmm13, xmm12
	paddw xmm5, xmm13
	psrlw xmm1, 8
	paddw xmm9, xmm1
	movdqa xmm13, xmm2
	pand xmm13, xmm12
	paddw xmm6, xmm13
	psrlw xmm2, 8
	paddw xmm10, xmm2
	movdqa xmm13, xmm3
	pand xmm13, xmm12
	paddw xmm7, xmm13
	psrlw xmm3, 8
	paddw xmm11, xmm3
	test r10, r10
	jne 21b
	movdqa xmm0, xmm4
	punpcklwd xmm0, xmm8
	punpckhwd xmm4, xmm8
	pxor xmm8, xmm8
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm8
	punpckhwd xmm1, xmm8
	movdqa xmm2, xmm4
	punpcklwd xmm2, xmm8
	punpckhwd xmm4, xmm8
	movdqu xmm13, XMMWORD PTR [rdi]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+16]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+16], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+32]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+32], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+48]
	paddd xmm4, xmm13
	psubd xmm4, xmm14
	movdqa xmm13, xmm4
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm4, xmm13
	psubd xmm4, xmm15
	movdqa xmm13, xmm4
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm4, xmm13
	movdqu XMMWORD PTR [rdi+48], xmm4
	movdqa xmm0, xmm5
	punpcklwd xmm0, xmm9
	punpckhwd xmm5, xmm9
	pxor xmm9, xmm9
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm9
	punpckhwd xmm1, xmm9
	movdqa xmm2, xmm5
	punpcklwd xmm2, xmm9
	punpckhwd xmm5, xmm9
	movdqu xmm13, XMMWORD PTR [rdi+64]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi+64], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+80]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+80], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+96]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+96], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+112]
	paddd xmm5, xmm13
	psubd xmm5, xmm14
	movdqa xmm13, xmm5
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm5, xmm13
	psubd xmm5, xmm15
	movdqa xmm13, xmm5
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm5, xmm13
	movdqu XMMWORD PTR [rdi+112], xmm5
	movdqa xmm0, xmm6
	punpcklwd xmm0, xmm10
	punpckhwd xmm6, xmm10
	pxor xmm10, xmm10
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm10
	punpckhwd xmm1, xmm10
	movdqa xmm2, xmm6
	punpcklwd xmm2, xmm10
	punpckhwd xmm6, xmm10
	movdqu xmm13, XMMWORD PTR [rdi+128]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi+128], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+144]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+144], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+160]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+160], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+176]
	paddd xmm6, xmm13
	psubd xmm6, xmm14
	movdqa xmm13, xmm6
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm6, xmm13
	psubd xmm6, xmm15
	movdqa xmm13, xmm6
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm6, xmm13
	movdqu XMMWORD PTR [rdi+176], xmm6
	movdqa xmm0, xmm7
	punpcklwd xmm0, xmm11
	punpckhwd xmm7, xmm11
	pxor xmm11, xmm11
	movdqa xmm1, xmm0
	punpcklwd xmm0, xmm11
	punpckhwd xmm1, xmm11
	movdqa xmm2, xmm7
	punpcklwd xmm2, xmm11
	punpckhwd xmm7, xmm11
	movdqu xmm13, XMMWORD PTR [rdi+192]
	paddd xmm0, xmm13
	psubd xmm0, xmm14
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	psubd xmm0, xmm15
	movdqa xmm13, xmm0
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm0, xmm13
	movdqu XMMWORD PTR [rdi+192], xmm0
	movdqu xmm13, XMMWORD PTR [rdi+208]
	paddd xmm1, xmm13
	psubd xmm1, xmm14
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	psubd xmm1, xmm15
	movdqa xmm13, xmm1
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm1, xmm13
	movdqu XMMWORD PTR [rdi+208], xmm1
	movdqu xmm13, XMMWORD PTR [rdi+224]
	paddd xmm2, xmm13
	psubd xmm2, xmm14
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	psubd xmm2, xmm15
	movdqa xmm13, xmm2
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm2, xmm13
	movdqu XMMWORD PTR [rdi+224], xmm2
	movdqu xmm13, XMMWORD PTR [rdi+240]
	paddd xmm7, xmm13
	psubd xmm7, xmm14
	movdqa xmm13, xmm7
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm7, xmm13
	psubd xmm7, xmm15
	movdqa xmm13, xmm7
	psrad xmm13, 31
	pand xmm13, xmm15
	paddd xmm7, xmm13
	movdqu XMMWORD PTR [rdi+240], xmm7
	mov rax, rcx
	shl rax, 2
	sub rsi, rax
	add rdx, 64
	add rdi, 256
	sub r9, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
