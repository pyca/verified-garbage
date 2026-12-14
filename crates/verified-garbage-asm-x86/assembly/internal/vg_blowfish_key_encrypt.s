// The functions of `src/internal/vg_blowfish_key_encrypt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_key_encrypt:
	mov ebx, DWORD PTR [esp+16]
	add ebx, 4096
	mov DWORD PTR [ebp+28], ebx
20:
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx]
	mov eax, DWORD PTR [ebp+16]
	xor eax, ecx
	mov DWORD PTR [ebp+16], eax
	mov esi, DWORD PTR [ebp+16]
	shr esi, 24
	and esi, 255
	mov edi, esi
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov ebx, DWORD PTR [esp+16]
21:
	cmp edi, 16
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	sub edi, 16
	movdqu xmm7, XMMWORD PTR [ebx]
	pand xmm7, xmm6
	por xmm0, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+256]
	pand xmm7, xmm6
	por xmm1, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+512]
	pand xmm7, xmm6
	por xmm2, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+768]
	pand xmm7, xmm6
	por xmm3, xmm7
	add ebx, 16
	mov ecx, DWORD PTR [esp+16]
	sub ecx, ebx
	cmp ecx, -256
	jne 21b
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	mov edx, esi
	and edx, 8
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pxor xmm5, xmm2
	pand xmm5, xmm6
	pxor xmm5, xmm2
	movdqa xmm1, xmm4
	punpcklqdq xmm4, xmm5
	punpckhqdq xmm1, xmm5
	mov edx, esi
	and edx, 4
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm1
	pand xmm4, xmm6
	pxor xmm4, xmm1
	mov edx, esi
	and edx, 2
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 16
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	mov edx, esi
	and edx, 1
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 8
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pslld xmm4, 24
	psrld xmm4, 24
	pshufd xmm0, xmm4, 245
	pslld xmm0, 8
	por xmm4, xmm0
	pshufd xmm0, xmm4, 2
	pslld xmm0, 16
	por xmm4, xmm0
	mov ecx, DWORD PTR [ebp+20]
	movd xmm0, ecx
	punpckldq xmm0, xmm4
	movq QWORD PTR [ebp+20], xmm0
	mov esi, DWORD PTR [ebp+16]
	shr esi, 16
	and esi, 255
	mov edi, esi
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov ebx, DWORD PTR [esp+16]
22:
	cmp edi, 16
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	sub edi, 16
	movdqu xmm7, XMMWORD PTR [ebx+1024]
	pand xmm7, xmm6
	por xmm0, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+1280]
	pand xmm7, xmm6
	por xmm1, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+1536]
	pand xmm7, xmm6
	por xmm2, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+1792]
	pand xmm7, xmm6
	por xmm3, xmm7
	add ebx, 16
	mov ecx, DWORD PTR [esp+16]
	sub ecx, ebx
	cmp ecx, -256
	jne 22b
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	mov edx, esi
	and edx, 8
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pxor xmm5, xmm2
	pand xmm5, xmm6
	pxor xmm5, xmm2
	movdqa xmm1, xmm4
	punpcklqdq xmm4, xmm5
	punpckhqdq xmm1, xmm5
	mov edx, esi
	and edx, 4
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm1
	pand xmm4, xmm6
	pxor xmm4, xmm1
	mov edx, esi
	and edx, 2
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 16
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	mov edx, esi
	and edx, 1
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 8
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pslld xmm4, 24
	psrld xmm4, 24
	pshufd xmm0, xmm4, 245
	pslld xmm0, 8
	por xmm4, xmm0
	pshufd xmm0, xmm4, 2
	pslld xmm0, 16
	por xmm4, xmm0
	mov ecx, DWORD PTR [ebp+24]
	movd xmm0, ecx
	paddd xmm4, xmm0
	mov ecx, DWORD PTR [ebp+20]
	movd xmm0, ecx
	punpckldq xmm0, xmm4
	movq QWORD PTR [ebp+20], xmm0
	mov esi, DWORD PTR [ebp+16]
	shr esi, 8
	and esi, 255
	mov edi, esi
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov ebx, DWORD PTR [esp+16]
23:
	cmp edi, 16
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	sub edi, 16
	movdqu xmm7, XMMWORD PTR [ebx+2048]
	pand xmm7, xmm6
	por xmm0, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+2304]
	pand xmm7, xmm6
	por xmm1, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+2560]
	pand xmm7, xmm6
	por xmm2, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+2816]
	pand xmm7, xmm6
	por xmm3, xmm7
	add ebx, 16
	mov ecx, DWORD PTR [esp+16]
	sub ecx, ebx
	cmp ecx, -256
	jne 23b
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	mov edx, esi
	and edx, 8
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pxor xmm5, xmm2
	pand xmm5, xmm6
	pxor xmm5, xmm2
	movdqa xmm1, xmm4
	punpcklqdq xmm4, xmm5
	punpckhqdq xmm1, xmm5
	mov edx, esi
	and edx, 4
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm1
	pand xmm4, xmm6
	pxor xmm4, xmm1
	mov edx, esi
	and edx, 2
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 16
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	mov edx, esi
	and edx, 1
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 8
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pslld xmm4, 24
	psrld xmm4, 24
	pshufd xmm0, xmm4, 245
	pslld xmm0, 8
	por xmm4, xmm0
	pshufd xmm0, xmm4, 2
	pslld xmm0, 16
	por xmm4, xmm0
	mov ecx, DWORD PTR [ebp+24]
	movd xmm0, ecx
	pxor xmm4, xmm0
	mov ecx, DWORD PTR [ebp+20]
	movd xmm0, ecx
	punpckldq xmm0, xmm4
	movq QWORD PTR [ebp+20], xmm0
	mov esi, DWORD PTR [ebp+16]
	and esi, 255
	mov edi, esi
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov ebx, DWORD PTR [esp+16]
24:
	cmp edi, 16
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	sub edi, 16
	movdqu xmm7, XMMWORD PTR [ebx+3072]
	pand xmm7, xmm6
	por xmm0, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+3328]
	pand xmm7, xmm6
	por xmm1, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+3584]
	pand xmm7, xmm6
	por xmm2, xmm7
	movdqu xmm7, XMMWORD PTR [ebx+3840]
	pand xmm7, xmm6
	por xmm3, xmm7
	add ebx, 16
	mov ecx, DWORD PTR [esp+16]
	sub ecx, ebx
	cmp ecx, -256
	jne 24b
	movdqa xmm4, xmm0
	punpckldq xmm4, xmm1
	punpckhdq xmm0, xmm1
	movdqa xmm5, xmm2
	punpckldq xmm5, xmm3
	punpckhdq xmm2, xmm3
	mov edx, esi
	and edx, 8
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pxor xmm5, xmm2
	pand xmm5, xmm6
	pxor xmm5, xmm2
	movdqa xmm1, xmm4
	punpcklqdq xmm4, xmm5
	punpckhqdq xmm1, xmm5
	mov edx, esi
	and edx, 4
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	pxor xmm4, xmm1
	pand xmm4, xmm6
	pxor xmm4, xmm1
	mov edx, esi
	and edx, 2
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 16
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	mov edx, esi
	and edx, 1
	cmp edx, 1
	sbb edx, edx
	movd xmm6, edx
	pshufd xmm6, xmm6, 0
	movdqa xmm0, xmm4
	psrld xmm0, 8
	pxor xmm4, xmm0
	pand xmm4, xmm6
	pxor xmm4, xmm0
	pslld xmm4, 24
	psrld xmm4, 24
	pshufd xmm0, xmm4, 245
	pslld xmm0, 8
	por xmm4, xmm0
	pshufd xmm0, xmm4, 2
	pslld xmm0, 16
	por xmm4, xmm0
	mov ecx, DWORD PTR [ebp+24]
	movd xmm0, ecx
	paddd xmm4, xmm0
	mov ecx, DWORD PTR [ebp+20]
	movd xmm0, ecx
	punpckldq xmm0, xmm4
	movq QWORD PTR [ebp+20], xmm0
	mov eax, DWORD PTR [ebp+20]
	xor eax, DWORD PTR [ebp+24]
	mov ecx, DWORD PTR [ebp+16]
	mov DWORD PTR [ebp+20], ecx
	mov DWORD PTR [ebp+16], eax
	mov ebx, DWORD PTR [ebp+28]
	add ebx, 4
	mov DWORD PTR [ebp+28], ebx
	mov ecx, DWORD PTR [esp+16]
	sub ecx, ebx
	cmp ecx, -4160
	jne 20b
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx]
	xor ecx, DWORD PTR [ebp+16]
	mov eax, DWORD PTR [ebx+4]
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], ecx
	ret
	.p2align 6
