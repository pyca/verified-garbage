// The functions of `src/internal/vg_cast5_scan5678.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_scan5678:
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_CAST5_S5678_STEPS}
	pop ecx
	mov ecx, eax
	mov edx, 16
	mov eax, -1
	movd xmm5, eax
	pshufd xmm5, xmm5, 0
	movdqa xmm6, xmm0
	pslld xmm6, 31
	psrld xmm6, 31
	paddd xmm6, xmm5
	pxor xmm6, xmm5
	movdqa xmm7, xmm0
	pslld xmm7, 30
	psrld xmm7, 31
	paddd xmm7, xmm5
	pxor xmm7, xmm5
	psrld xmm0, 2
	pxor xmm1, xmm1
20:
	movdqu xmm2, XMMWORD PTR [ecx]
	movdqu xmm3, XMMWORD PTR [ecx+16]
	pand xmm3, xmm6
	pxor xmm2, xmm3
	movdqu xmm3, XMMWORD PTR [ecx+32]
	movdqu xmm4, XMMWORD PTR [ecx+48]
	pand xmm4, xmm6
	pxor xmm3, xmm4
	pand xmm3, xmm7
	pxor xmm2, xmm3
	movdqa xmm3, xmm0
	psraw xmm3, 15
	pandn xmm3, xmm2
	pxor xmm1, xmm3
	paddd xmm0, xmm5
	movdqu xmm2, XMMWORD PTR [ecx+64]
	movdqu xmm3, XMMWORD PTR [ecx+80]
	pand xmm3, xmm6
	pxor xmm2, xmm3
	movdqu xmm3, XMMWORD PTR [ecx+96]
	movdqu xmm4, XMMWORD PTR [ecx+112]
	pand xmm4, xmm6
	pxor xmm3, xmm4
	pand xmm3, xmm7
	pxor xmm2, xmm3
	movdqa xmm3, xmm0
	psraw xmm3, 15
	pandn xmm3, xmm2
	pxor xmm1, xmm3
	paddd xmm0, xmm5
	movdqu xmm2, XMMWORD PTR [ecx+128]
	movdqu xmm3, XMMWORD PTR [ecx+144]
	pand xmm3, xmm6
	pxor xmm2, xmm3
	movdqu xmm3, XMMWORD PTR [ecx+160]
	movdqu xmm4, XMMWORD PTR [ecx+176]
	pand xmm4, xmm6
	pxor xmm3, xmm4
	pand xmm3, xmm7
	pxor xmm2, xmm3
	movdqa xmm3, xmm0
	psraw xmm3, 15
	pandn xmm3, xmm2
	pxor xmm1, xmm3
	paddd xmm0, xmm5
	movdqu xmm2, XMMWORD PTR [ecx+192]
	movdqu xmm3, XMMWORD PTR [ecx+208]
	pand xmm3, xmm6
	pxor xmm2, xmm3
	movdqu xmm3, XMMWORD PTR [ecx+224]
	movdqu xmm4, XMMWORD PTR [ecx+240]
	pand xmm4, xmm6
	pxor xmm3, xmm4
	pand xmm3, xmm7
	pxor xmm2, xmm3
	movdqa xmm3, xmm0
	psraw xmm3, 15
	pandn xmm3, xmm2
	pxor xmm1, xmm3
	paddd xmm0, xmm5
	add ecx, 256
	sub edx, 1
	jne 20b
	ret
	.p2align 6
