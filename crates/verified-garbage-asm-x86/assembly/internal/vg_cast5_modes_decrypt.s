// The functions of `src/internal/vg_cast5_modes_decrypt.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_modes_decrypt:
	mov edx, DWORD PTR [esi+56]
	mov ecx, DWORD PTR [edx]
	bswap ecx
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [edx+4]
	bswap ebx
	mov edx, DWORD PTR [esi+52]
	add edx, edx
	add edx, edx
	mov ecx, DWORD PTR [esi+48]
	add edx, ecx
	sub edx, 4
	mov DWORD PTR [esi+64], edx
	mov ecx, DWORD PTR [esi+52]
	shr ecx, 2
	add ecx, 1
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+52]
	cmp ecx, 16
	je 20f
	jmp 21f
20:
	mov edx, DWORD PTR [esi+64]
	mov eax, DWORD PTR [edx]
	add eax, ebx
	mov ecx, DWORD PTR [edx+64]
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 31
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 30
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 28
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 24
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 16
	xor eax, edi
	and eax, edx
	xor eax, edi
	mov ecx, eax
	and ecx, 255
	mov edx, eax
	shr edx, 8
	and edx, 255
	mov edi, eax
	shr edi, 16
	and edi, 255
	shr eax, 24
	movd xmm0, ecx
	movd xmm4, edx
	punpckldq xmm0, xmm4
	movd xmm4, edi
	movd xmm5, eax
	punpckldq xmm4, xmm5
	punpcklqdq xmm0, xmm4
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_CAST5_S1234_STEPS}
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
22:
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
	jne 22b
	movdqu XMMWORD PTR [esi], xmm1
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+8]
	sub eax, DWORD PTR [esi+4]
	add eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+72], ebx
	mov ebx, eax
	mov edx, DWORD PTR [esi+64]
	sub edx, 4
	mov DWORD PTR [esi+64], edx
21:
23:
	mov edx, DWORD PTR [esi+64]
	mov eax, DWORD PTR [edx]
	sub eax, ebx
	mov ecx, DWORD PTR [edx+64]
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 31
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 30
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 28
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 24
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 16
	xor eax, edi
	and eax, edx
	xor eax, edi
	mov ecx, eax
	and ecx, 255
	mov edx, eax
	shr edx, 8
	and edx, 255
	mov edi, eax
	shr edi, 16
	and edi, 255
	shr eax, 24
	movd xmm0, ecx
	movd xmm4, edx
	punpckldq xmm0, xmm4
	movd xmm4, edi
	movd xmm5, eax
	punpckldq xmm4, xmm5
	punpcklqdq xmm0, xmm4
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_CAST5_S1234_STEPS}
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
24:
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
	jne 24b
	movdqu XMMWORD PTR [esi], xmm1
	mov eax, DWORD PTR [esi+12]
	add eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+4]
	sub eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+72], ebx
	mov ebx, eax
	mov edx, DWORD PTR [esi+64]
	sub edx, 4
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+64]
	mov eax, DWORD PTR [edx]
	xor eax, ebx
	mov ecx, DWORD PTR [edx+64]
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 31
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 30
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 28
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 24
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 16
	xor eax, edi
	and eax, edx
	xor eax, edi
	mov ecx, eax
	and ecx, 255
	mov edx, eax
	shr edx, 8
	and edx, 255
	mov edi, eax
	shr edi, 16
	and edi, 255
	shr eax, 24
	movd xmm0, ecx
	movd xmm4, edx
	punpckldq xmm0, xmm4
	movd xmm4, edi
	movd xmm5, eax
	punpckldq xmm4, xmm5
	punpcklqdq xmm0, xmm4
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_CAST5_S1234_STEPS}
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
25:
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
	jne 25b
	movdqu XMMWORD PTR [esi], xmm1
	mov eax, DWORD PTR [esi+12]
	sub eax, DWORD PTR [esi+8]
	add eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+72], ebx
	mov ebx, eax
	mov edx, DWORD PTR [esi+64]
	sub edx, 4
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+64]
	mov eax, DWORD PTR [edx]
	add eax, ebx
	mov ecx, DWORD PTR [edx+64]
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 31
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 30
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 28
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 24
	xor eax, edi
	and eax, edx
	xor eax, edi
	shr ecx, 1
	mov edx, ecx
	and edx, 1
	sub edx, 1
	mov edi, eax
	ror edi, 16
	xor eax, edi
	and eax, edx
	xor eax, edi
	mov ecx, eax
	and ecx, 255
	mov edx, eax
	shr edx, 8
	and edx, 255
	mov edi, eax
	shr edi, 16
	and edi, 255
	shr eax, 24
	movd xmm0, ecx
	movd xmm4, edx
	punpckldq xmm0, xmm4
	movd xmm4, edi
	movd xmm5, eax
	punpckldq xmm4, xmm5
	punpcklqdq xmm0, xmm4
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_CAST5_S1234_STEPS}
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
26:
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
	jne 26b
	movdqu XMMWORD PTR [esi], xmm1
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+8]
	sub eax, DWORD PTR [esi+4]
	add eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+72], ebx
	mov ebx, eax
	mov edx, DWORD PTR [esi+64]
	sub edx, 4
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+68]
	sub edx, 1
	mov DWORD PTR [esi+68], edx
	jne 23b
	mov edx, DWORD PTR [esi+56]
	mov eax, DWORD PTR [esi+280]
	mov ecx, DWORD PTR [esi+284]
	bswap ebx
	mov DWORD PTR [edx], ebx
	mov ebx, DWORD PTR [esi+72]
	bswap ebx
	mov DWORD PTR [edx+4], ebx
	mov DWORD PTR [esi+280], eax
	mov DWORD PTR [esi+284], ecx
	mov edi, esi
	ret
	.p2align 6
