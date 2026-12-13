// The functions of `src/internal/vg_seed_crypt4_aesni.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_crypt4_aesni:
	mov ebx, DWORD PTR [edi]
	mov esi, edi
	add esi, 96
	mov eax, 8
	movdqu xmm7, XMMWORD PTR [ebx]
	movdqu xmm4, XMMWORD PTR [ebx+256]
	movdqu xmm0, XMMWORD PTR [edi+608]
	pshufb xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [edi+624]
	pshufb xmm1, xmm4
	movdqu xmm2, XMMWORD PTR [edi+640]
	pshufb xmm2, xmm4
	movdqu xmm3, XMMWORD PTR [edi+656]
	pshufb xmm3, xmm4
	movdqa xmm4, xmm0
	punpcklqdq xmm0, xmm1
	pshufd xmm0, xmm0, 216
	punpckhqdq xmm4, xmm1
	pshufd xmm4, xmm4, 216
	movdqa xmm5, xmm2
	punpcklqdq xmm2, xmm3
	pshufd xmm2, xmm2, 216
	punpckhqdq xmm5, xmm3
	pshufd xmm5, xmm5, 216
	movdqa xmm3, xmm0
	punpcklqdq xmm0, xmm2
	punpckhqdq xmm3, xmm2
	movdqa xmm1, xmm4
	punpcklqdq xmm4, xmm5
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [edi+16], xmm0
	movdqu XMMWORD PTR [edi+32], xmm3
	movdqa xmm5, xmm4
	movdqa xmm0, xmm1
20:
	movdqu XMMWORD PTR [edi+48], xmm5
	movdqu XMMWORD PTR [edi+64], xmm0
	movdqu xmm1, XMMWORD PTR [esi]
	pxor xmm5, xmm1
	movdqu xmm1, XMMWORD PTR [esi+16]
	pxor xmm0, xmm1
	pxor xmm0, xmm5
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	aesenclast xmm1, xmm7
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [ebx+48]
	pshufb xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+80]
	pshufb xmm4, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+64]
	pshufb xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm1
	pxor xmm0, xmm6
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pand xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+144]
	pand xmm1, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pand xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+176]
	pand xmm6, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm6, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+128]
	pand xmm0, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm0, xmm3
	pxor xmm0, xmm1
	pxor xmm2, xmm6
	pxor xmm0, xmm2
	movdqu XMMWORD PTR [edi+80], xmm0
	paddd xmm0, xmm5
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	aesenclast xmm1, xmm7
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [ebx+48]
	pshufb xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+80]
	pshufb xmm4, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+64]
	pshufb xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm1
	pxor xmm0, xmm6
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pand xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+144]
	pand xmm1, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pand xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+176]
	pand xmm6, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm6, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+128]
	pand xmm0, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm0, xmm3
	pxor xmm0, xmm1
	pxor xmm2, xmm6
	pxor xmm0, xmm2
	movdqa xmm5, xmm0
	movdqu xmm1, XMMWORD PTR [edi+80]
	paddd xmm0, xmm1
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	aesenclast xmm1, xmm7
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [ebx+48]
	pshufb xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+80]
	pshufb xmm4, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+64]
	pshufb xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm1
	pxor xmm0, xmm6
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pand xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+144]
	pand xmm1, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pand xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+176]
	pand xmm6, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm6, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+128]
	pand xmm0, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm0, xmm3
	pxor xmm0, xmm1
	pxor xmm2, xmm6
	pxor xmm0, xmm2
	paddd xmm5, xmm0
	movdqu xmm1, XMMWORD PTR [edi+16]
	pxor xmm5, xmm1
	movdqu xmm1, XMMWORD PTR [edi+32]
	pxor xmm0, xmm1
	movdqu XMMWORD PTR [edi+16], xmm5
	movdqu XMMWORD PTR [edi+32], xmm0
	movdqu xmm1, XMMWORD PTR [esi+32]
	pxor xmm5, xmm1
	movdqu xmm1, XMMWORD PTR [esi+48]
	pxor xmm0, xmm1
	pxor xmm0, xmm5
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	aesenclast xmm1, xmm7
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [ebx+48]
	pshufb xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+80]
	pshufb xmm4, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+64]
	pshufb xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm1
	pxor xmm0, xmm6
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pand xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+144]
	pand xmm1, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pand xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+176]
	pand xmm6, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm6, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+128]
	pand xmm0, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm0, xmm3
	pxor xmm0, xmm1
	pxor xmm2, xmm6
	pxor xmm0, xmm2
	movdqu XMMWORD PTR [edi+80], xmm0
	paddd xmm0, xmm5
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	aesenclast xmm1, xmm7
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [ebx+48]
	pshufb xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+80]
	pshufb xmm4, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+64]
	pshufb xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm1
	pxor xmm0, xmm6
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pand xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+144]
	pand xmm1, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pand xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+176]
	pand xmm6, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm6, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+128]
	pand xmm0, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm0, xmm3
	pxor xmm0, xmm1
	pxor xmm2, xmm6
	pxor xmm0, xmm2
	movdqa xmm5, xmm0
	movdqu xmm1, XMMWORD PTR [edi+80]
	paddd xmm0, xmm1
	movdqa xmm2, xmm7
	pand xmm2, xmm0
	psrld xmm0, 4
	pand xmm0, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+16]
	pshufb xmm1, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+32]
	pshufb xmm4, xmm0
	pxor xmm1, xmm4
	aesenclast xmm1, xmm7
	movdqa xmm2, xmm7
	pand xmm2, xmm1
	psrld xmm1, 4
	pand xmm1, xmm7
	movdqu xmm0, XMMWORD PTR [ebx+48]
	pshufb xmm0, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+80]
	pshufb xmm4, xmm2
	movdqu xmm6, XMMWORD PTR [ebx+64]
	pshufb xmm6, xmm1
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm1
	pxor xmm0, xmm6
	pxor xmm4, xmm2
	movdqu xmm3, XMMWORD PTR [ebx+112]
	pand xmm4, xmm3
	pxor xmm0, xmm4
	movdqu xmm1, XMMWORD PTR [ebx+144]
	pand xmm1, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+160]
	pand xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+224]
	pshufb xmm2, xmm3
	movdqu xmm6, XMMWORD PTR [ebx+176]
	pand xmm6, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+240]
	pshufb xmm6, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+128]
	pand xmm0, xmm3
	movdqu xmm3, XMMWORD PTR [ebx+192]
	pshufb xmm0, xmm3
	pxor xmm0, xmm1
	pxor xmm2, xmm6
	pxor xmm0, xmm2
	paddd xmm5, xmm0
	movdqu xmm1, XMMWORD PTR [edi+48]
	pxor xmm5, xmm1
	movdqu xmm1, XMMWORD PTR [edi+64]
	pxor xmm0, xmm1
	add esi, 64
	sub eax, 1
	jne 20b
	movdqa xmm1, xmm0
	movdqa xmm0, xmm5
	movdqu xmm2, XMMWORD PTR [edi+16]
	movdqu xmm3, XMMWORD PTR [edi+32]
	movdqa xmm4, xmm0
	punpcklqdq xmm0, xmm1
	pshufd xmm0, xmm0, 216
	punpckhqdq xmm4, xmm1
	pshufd xmm4, xmm4, 216
	movdqa xmm5, xmm2
	punpcklqdq xmm2, xmm3
	pshufd xmm2, xmm2, 216
	punpckhqdq xmm5, xmm3
	pshufd xmm5, xmm5, 216
	movdqa xmm3, xmm0
	punpcklqdq xmm0, xmm2
	punpckhqdq xmm3, xmm2
	movdqa xmm1, xmm4
	punpcklqdq xmm4, xmm5
	punpckhqdq xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+256]
	pshufb xmm0, xmm2
	pshufb xmm3, xmm2
	pshufb xmm4, xmm2
	pshufb xmm1, xmm2
	movdqu XMMWORD PTR [edi+608], xmm0
	movdqu XMMWORD PTR [edi+624], xmm3
	movdqu XMMWORD PTR [edi+640], xmm4
	movdqu XMMWORD PTR [edi+656], xmm1
	ret
	.p2align 6
