// The functions of `src/blowfish.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key_ssse3:
	lea esp, [esp-416]
	mov eax, DWORD PTR [esp+420]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+424]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+428]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov ebp, eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_BLOWFISH_INIT}
	pop ecx
	mov ebx, DWORD PTR [esp+12]
	mov ecx, 65
3:
	movdqu xmm0, XMMWORD PTR [eax]
	movdqu xmm1, XMMWORD PTR [eax+16]
	movdqu xmm2, XMMWORD PTR [eax+32]
	movdqu xmm3, XMMWORD PTR [eax+48]
	movdqu XMMWORD PTR [ebx], xmm0
	movdqu XMMWORD PTR [ebx+16], xmm1
	movdqu XMMWORD PTR [ebx+32], xmm2
	movdqu XMMWORD PTR [ebx+48], xmm3
	add eax, 64
	add ebx, 64
	sub ecx, 1
	jne 3b
	movq xmm0, QWORD PTR [eax]
	movq QWORD PTR [ebx], xmm0
	jmp 4f
	.skip 11286, 0xcc
4:
	mov esi, 0
	mov ebx, DWORD PTR [esp+12]
	add ebx, 0
	mov edi, 18
20:
	mov edx, 0
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 21f
	jmp 22f
21:
	mov esi, 0
22:
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 23f
	jmp 24f
23:
	mov esi, 0
24:
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 25f
	jmp 26f
25:
	mov esi, 0
26:
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 27f
	jmp 28f
27:
	mov esi, 0
28:
	mov eax, DWORD PTR [ebx+4096]
	xor eax, edx
	mov DWORD PTR [ebx+4096], eax
	add ebx, 4
	sub edi, 1
	jne 20b
	mov eax, 0
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], eax
	mov ebx, DWORD PTR [esp+12]
	add ebx, 4096
	mov DWORD PTR [ebp+32], ebx
	mov ecx, 9
	mov DWORD PTR [ebp+36], ecx
29:
	mov edx, DWORD PTR [ebp+16]
	mov esi, DWORD PTR [esp+12]
	mov edi, ebp
	mov ebp, DWORD PTR [ebp+20]
	call {vg_blowfish_encrypt_block_ssse3}
	mov ebp, edi
	mov DWORD PTR [ebp+16], ecx
	mov DWORD PTR [ebp+20], edx
	mov ebx, DWORD PTR [ebp+32]
	mov edx, DWORD PTR [ebp+36]
	mov eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebx+4], eax
	add ebx, 8
	mov DWORD PTR [ebp+32], ebx
	sub edx, 1
	mov DWORD PTR [ebp+36], edx
	jne 29b
	mov ebx, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+32], ebx
	mov ecx, 512
	mov DWORD PTR [ebp+36], ecx
210:
	mov edx, DWORD PTR [ebp+16]
	mov esi, DWORD PTR [esp+12]
	mov edi, ebp
	mov ebp, DWORD PTR [ebp+20]
	call {vg_blowfish_encrypt_block_ssse3}
	mov ebp, edi
	mov DWORD PTR [ebp+16], ecx
	mov DWORD PTR [ebp+20], edx
	mov ebx, DWORD PTR [ebp+32]
	mov edx, DWORD PTR [ebp+36]
	mov eax, DWORD PTR [ebp+16]
	mov BYTE PTR [ebx], al
	shr eax, 8
	mov BYTE PTR [ebx+256], al
	shr eax, 8
	mov BYTE PTR [ebx+512], al
	shr eax, 8
	mov BYTE PTR [ebx+768], al
	mov eax, DWORD PTR [ebp+20]
	mov BYTE PTR [ebx+1], al
	shr eax, 8
	mov BYTE PTR [ebx+257], al
	shr eax, 8
	mov BYTE PTR [ebx+513], al
	shr eax, 8
	mov BYTE PTR [ebx+769], al
	add ebx, 2
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	test ecx, 255
	je 211f
	jmp 212f
211:
	add ebx, 768
212:
	mov DWORD PTR [ebp+32], ebx
	sub edx, 1
	mov DWORD PTR [ebp+36], edx
	jne 210b
	mov ebx, DWORD PTR [ebp]
	mov esi, DWORD PTR [ebp+4]
	mov edi, DWORD PTR [ebp+8]
	mov ebp, DWORD PTR [ebp+12]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	movdqu XMMWORD PTR [esp+52], xmm0
	movdqu XMMWORD PTR [esp+68], xmm0
	movdqu XMMWORD PTR [esp+84], xmm0
	movdqu XMMWORD PTR [esp+100], xmm0
	movdqu XMMWORD PTR [esp+116], xmm0
	movdqu XMMWORD PTR [esp+132], xmm0
	movdqu XMMWORD PTR [esp+148], xmm0
	movdqu XMMWORD PTR [esp+164], xmm0
	movdqu XMMWORD PTR [esp+180], xmm0
	movdqu XMMWORD PTR [esp+196], xmm0
	movdqu XMMWORD PTR [esp+212], xmm0
	movdqu XMMWORD PTR [esp+228], xmm0
	movdqu XMMWORD PTR [esp+244], xmm0
	movdqu XMMWORD PTR [esp+260], xmm0
	movdqu XMMWORD PTR [esp+276], xmm0
	movdqu XMMWORD PTR [esp+292], xmm0
	movdqu XMMWORD PTR [esp+308], xmm0
	movdqu XMMWORD PTR [esp+324], xmm0
	movdqu XMMWORD PTR [esp+340], xmm0
	movdqu XMMWORD PTR [esp+356], xmm0
	movdqu XMMWORD PTR [esp+372], xmm0
	movdqu XMMWORD PTR [esp+388], xmm0
	lea esp, [esp+416]
	lea esp, [esp-424]
	mov ecx, 0
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+412], ecx
	mov DWORD PTR [esp+416], ecx
	mov DWORD PTR [esp+420], ecx
	lea esp, [esp+424]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_blowfish_expand_key:
	lea esp, [esp-84]
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov ebp, eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_BLOWFISH_INIT}
	pop ecx
	mov ebx, DWORD PTR [esp+12]
	mov ecx, 65
3:
	movdqu xmm0, XMMWORD PTR [eax]
	movdqu xmm1, XMMWORD PTR [eax+16]
	movdqu xmm2, XMMWORD PTR [eax+32]
	movdqu xmm3, XMMWORD PTR [eax+48]
	movdqu XMMWORD PTR [ebx], xmm0
	movdqu XMMWORD PTR [ebx+16], xmm1
	movdqu XMMWORD PTR [ebx+32], xmm2
	movdqu XMMWORD PTR [ebx+48], xmm3
	add eax, 64
	add ebx, 64
	sub ecx, 1
	jne 3b
	movq xmm0, QWORD PTR [eax]
	movq QWORD PTR [ebx], xmm0
	jmp 4f
	.skip 11286, 0xcc
4:
	mov esi, 0
	mov ebx, DWORD PTR [esp+12]
	add ebx, 0
	mov edi, 18
20:
	mov edx, 0
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 21f
	jmp 22f
21:
	mov esi, 0
22:
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 23f
	jmp 24f
23:
	mov esi, 0
24:
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 25f
	jmp 26f
25:
	mov esi, 0
26:
	mov eax, DWORD PTR [esp+4]
	add eax, esi
	movzx ecx, BYTE PTR [eax]
	ror edx, 24
	or edx, ecx
	add esi, 1
	mov eax, DWORD PTR [esp+8]
	cmp esi, eax
	je 27f
	jmp 28f
27:
	mov esi, 0
28:
	mov eax, DWORD PTR [ebx+4096]
	xor eax, edx
	mov DWORD PTR [ebx+4096], eax
	add ebx, 4
	sub edi, 1
	jne 20b
	mov eax, 0
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], eax
	mov ebx, DWORD PTR [esp+12]
	add ebx, 4096
	mov DWORD PTR [ebp+32], ebx
	mov ecx, 9
	mov DWORD PTR [ebp+36], ecx
29:
	mov ebx, DWORD PTR [esp+12]
	add ebx, 4096
	mov DWORD PTR [ebp+28], ebx
210:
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
	mov ebx, DWORD PTR [esp+12]
211:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 211b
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
	mov ebx, DWORD PTR [esp+12]
212:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 212b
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
	mov ebx, DWORD PTR [esp+12]
213:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 213b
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
	mov ebx, DWORD PTR [esp+12]
214:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 214b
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -4160
	jne 210b
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx]
	xor ecx, DWORD PTR [ebp+16]
	mov eax, DWORD PTR [ebx+4]
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], ecx
	mov ebx, DWORD PTR [ebp+32]
	mov edx, DWORD PTR [ebp+36]
	mov eax, DWORD PTR [ebp+16]
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebx+4], eax
	add ebx, 8
	mov DWORD PTR [ebp+32], ebx
	sub edx, 1
	mov DWORD PTR [ebp+36], edx
	jne 29b
	mov ebx, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+32], ebx
	mov ecx, 512
	mov DWORD PTR [ebp+36], ecx
215:
	mov ebx, DWORD PTR [esp+12]
	add ebx, 4096
	mov DWORD PTR [ebp+28], ebx
216:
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
	mov ebx, DWORD PTR [esp+12]
217:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 217b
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
	mov ebx, DWORD PTR [esp+12]
218:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 218b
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
	mov ebx, DWORD PTR [esp+12]
219:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 219b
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
	mov ebx, DWORD PTR [esp+12]
220:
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -256
	jne 220b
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
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	cmp ecx, -4160
	jne 216b
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx]
	xor ecx, DWORD PTR [ebp+16]
	mov eax, DWORD PTR [ebx+4]
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], ecx
	mov ebx, DWORD PTR [ebp+32]
	mov edx, DWORD PTR [ebp+36]
	mov eax, DWORD PTR [ebp+16]
	mov BYTE PTR [ebx], al
	shr eax, 8
	mov BYTE PTR [ebx+256], al
	shr eax, 8
	mov BYTE PTR [ebx+512], al
	shr eax, 8
	mov BYTE PTR [ebx+768], al
	mov eax, DWORD PTR [ebp+20]
	mov BYTE PTR [ebx+1], al
	shr eax, 8
	mov BYTE PTR [ebx+257], al
	shr eax, 8
	mov BYTE PTR [ebx+513], al
	shr eax, 8
	mov BYTE PTR [ebx+769], al
	add ebx, 2
	mov ecx, DWORD PTR [esp+12]
	sub ecx, ebx
	test ecx, 255
	je 221f
	jmp 222f
221:
	add ebx, 768
222:
	mov DWORD PTR [ebp+32], ebx
	sub edx, 1
	mov DWORD PTR [ebp+36], edx
	jne 215b
	mov ebx, DWORD PTR [ebp]
	mov esi, DWORD PTR [ebp+4]
	mov edi, DWORD PTR [ebp+8]
	mov ebp, DWORD PTR [ebp+12]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	lea esp, [esp+84]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-84]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	mov DWORD PTR [esp+80], ecx
	lea esp, [esp+84]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_blowfish_ecb_encrypt_ssse3:
	lea esp, [esp-912]
	mov eax, DWORD PTR [esp+916]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+920]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+924]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+848], ebx
	mov DWORD PTR [eax+852], esi
	mov DWORD PTR [eax+856], edi
	mov DWORD PTR [eax+860], ebp
	mov edi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [edi+864], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+868], eax
	mov eax, DWORD PTR [edi+868]
	cmp eax, 16
	jb 20f
21:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [edi+444], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [edi+448], eax
	mov eax, DWORD PTR [esi+68]
	mov DWORD PTR [edi+452], eax
	mov eax, DWORD PTR [esi+72]
	mov DWORD PTR [edi+456], eax
	mov eax, DWORD PTR [esi+76]
	mov DWORD PTR [edi+460], eax
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [edi+464], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [edi+468], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [edi+472], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [edi+476], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [edi+480], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [edi+484], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [edi+488], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [edi+492], eax
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [edi+496], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [edi+500], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [edi+504], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [edi+508], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [edi+416]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [edi+420]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [edi+424]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [edi+428]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [edi+432]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [edi+436]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [edi+440]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [edi+444]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [edi+448]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [edi+452]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [edi+456]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [edi+460]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [edi+464]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [edi+468]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [edi+472]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [edi+476]
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [edi+480]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [edi+484]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [edi+488]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [edi+492]
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [edi+496]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [edi+500]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [edi+504]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [edi+508]
	mov DWORD PTR [esi+124], eax
	add esi, 128
	sub ebp, 16
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 16
	jae 21b
20:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 8
	jb 22f
23:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [edi+444], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [edi+416]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [edi+420]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [edi+424]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [edi+428]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [edi+432]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [edi+436]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [edi+440]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [edi+444]
	mov DWORD PTR [esi+60], eax
	add esi, 64
	sub ebp, 8
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 8
	jae 23b
22:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 4
	jb 24f
25:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+412], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	add esi, 32
	sub ebp, 4
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 4
	jae 25b
24:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 2
	jb 26f
27:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub ebp, 2
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 2
	jae 27b
26:
	mov eax, DWORD PTR [edi+868]
	test eax, eax
	je 28f
29:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub ebp, 1
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	jne 29b
28:
	mov ebx, DWORD PTR [edi+848]
	mov esi, DWORD PTR [edi+852]
	mov ebp, DWORD PTR [edi+860]
	mov edi, DWORD PTR [edi+856]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	movdqu XMMWORD PTR [esp+52], xmm0
	movdqu XMMWORD PTR [esp+68], xmm0
	movdqu XMMWORD PTR [esp+84], xmm0
	movdqu XMMWORD PTR [esp+100], xmm0
	movdqu XMMWORD PTR [esp+116], xmm0
	movdqu XMMWORD PTR [esp+132], xmm0
	movdqu XMMWORD PTR [esp+148], xmm0
	movdqu XMMWORD PTR [esp+164], xmm0
	movdqu XMMWORD PTR [esp+180], xmm0
	movdqu XMMWORD PTR [esp+196], xmm0
	movdqu XMMWORD PTR [esp+212], xmm0
	movdqu XMMWORD PTR [esp+228], xmm0
	movdqu XMMWORD PTR [esp+244], xmm0
	movdqu XMMWORD PTR [esp+260], xmm0
	movdqu XMMWORD PTR [esp+276], xmm0
	movdqu XMMWORD PTR [esp+292], xmm0
	movdqu XMMWORD PTR [esp+308], xmm0
	movdqu XMMWORD PTR [esp+324], xmm0
	movdqu XMMWORD PTR [esp+340], xmm0
	movdqu XMMWORD PTR [esp+356], xmm0
	movdqu XMMWORD PTR [esp+372], xmm0
	movdqu XMMWORD PTR [esp+388], xmm0
	movdqu XMMWORD PTR [esp+404], xmm0
	movdqu XMMWORD PTR [esp+420], xmm0
	movdqu XMMWORD PTR [esp+436], xmm0
	movdqu XMMWORD PTR [esp+452], xmm0
	movdqu XMMWORD PTR [esp+468], xmm0
	movdqu XMMWORD PTR [esp+484], xmm0
	movdqu XMMWORD PTR [esp+500], xmm0
	movdqu XMMWORD PTR [esp+516], xmm0
	movdqu XMMWORD PTR [esp+532], xmm0
	movdqu XMMWORD PTR [esp+548], xmm0
	movdqu XMMWORD PTR [esp+564], xmm0
	movdqu XMMWORD PTR [esp+580], xmm0
	movdqu XMMWORD PTR [esp+596], xmm0
	movdqu XMMWORD PTR [esp+612], xmm0
	movdqu XMMWORD PTR [esp+628], xmm0
	movdqu XMMWORD PTR [esp+644], xmm0
	movdqu XMMWORD PTR [esp+660], xmm0
	movdqu XMMWORD PTR [esp+676], xmm0
	movdqu XMMWORD PTR [esp+692], xmm0
	movdqu XMMWORD PTR [esp+708], xmm0
	movdqu XMMWORD PTR [esp+724], xmm0
	movdqu XMMWORD PTR [esp+740], xmm0
	movdqu XMMWORD PTR [esp+756], xmm0
	movdqu XMMWORD PTR [esp+772], xmm0
	movdqu XMMWORD PTR [esp+788], xmm0
	movdqu XMMWORD PTR [esp+804], xmm0
	movdqu XMMWORD PTR [esp+820], xmm0
	movdqu XMMWORD PTR [esp+836], xmm0
	movdqu XMMWORD PTR [esp+852], xmm0
	movdqu XMMWORD PTR [esp+868], xmm0
	movdqu XMMWORD PTR [esp+884], xmm0
	mov DWORD PTR [esp+900], ecx
	mov DWORD PTR [esp+904], ecx
	lea esp, [esp+912]
	lea esp, [esp-920]
	mov ecx, 0
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+916], ecx
	lea esp, [esp+920]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_blowfish_ecb_encrypt:
	lea esp, [esp-276]
	mov eax, DWORD PTR [esp+280]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+284]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+288]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov ebp, eax
	mov ecx, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+32], ecx
	mov ecx, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+36], ecx
	test ecx, ecx
	je 20f
21:
	mov ebx, DWORD PTR [ebp+32]
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [ebp+20], eax
	mov ebx, DWORD PTR [esp+4]
	add ebx, 4096
	mov DWORD PTR [ebp+28], ebx
22:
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
	mov ebx, DWORD PTR [esp+4]
23:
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
	mov ecx, DWORD PTR [esp+4]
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
	mov ebx, DWORD PTR [esp+4]
24:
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
	mov ecx, DWORD PTR [esp+4]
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
	mov esi, DWORD PTR [ebp+16]
	shr esi, 8
	and esi, 255
	mov edi, esi
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov ebx, DWORD PTR [esp+4]
25:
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
	mov ecx, DWORD PTR [esp+4]
	sub ecx, ebx
	cmp ecx, -256
	jne 25b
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
	mov ebx, DWORD PTR [esp+4]
26:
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
	mov ecx, DWORD PTR [esp+4]
	sub ecx, ebx
	cmp ecx, -256
	jne 26b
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
	mov ecx, DWORD PTR [esp+4]
	sub ecx, ebx
	cmp ecx, -4160
	jne 22b
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx]
	xor ecx, DWORD PTR [ebp+16]
	mov eax, DWORD PTR [ebx+4]
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], ecx
	mov ebx, DWORD PTR [ebp+32]
	mov edx, DWORD PTR [ebp+36]
	mov eax, DWORD PTR [ebp+16]
	bswap eax
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebp+20]
	bswap eax
	mov DWORD PTR [ebx+4], eax
	add ebx, 8
	mov DWORD PTR [ebp+32], ebx
	sub edx, 1
	mov DWORD PTR [ebp+36], edx
	jne 21b
20:
	mov ebx, DWORD PTR [ebp]
	mov esi, DWORD PTR [ebp+4]
	mov edi, DWORD PTR [ebp+8]
	mov ebp, DWORD PTR [ebp+12]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	lea esp, [esp+276]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-276]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	mov DWORD PTR [esp+272], ecx
	lea esp, [esp+276]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_blowfish_ecb_decrypt_ssse3:
	lea esp, [esp-912]
	mov eax, DWORD PTR [esp+916]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+920]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+924]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+848], ebx
	mov DWORD PTR [eax+852], esi
	mov DWORD PTR [eax+856], edi
	mov DWORD PTR [eax+860], ebp
	mov edi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [edi+864], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+868], eax
	mov eax, DWORD PTR [edi+868]
	cmp eax, 16
	jb 20f
21:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [edi+444], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [edi+448], eax
	mov eax, DWORD PTR [esi+68]
	mov DWORD PTR [edi+452], eax
	mov eax, DWORD PTR [esi+72]
	mov DWORD PTR [edi+456], eax
	mov eax, DWORD PTR [esi+76]
	mov DWORD PTR [edi+460], eax
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [edi+464], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [edi+468], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [edi+472], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [edi+476], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [edi+480], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [edi+484], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [edi+488], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [edi+492], eax
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [edi+496], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [edi+500], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [edi+504], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [edi+508], eax
	mov esi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esi+4164]
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [esi+4160]
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [esi+4156]
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [esi+4152]
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [esi+4148]
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [esi+4144]
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [esi+4140]
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [esi+4136]
	mov DWORD PTR [edi+796], eax
	mov eax, DWORD PTR [esi+4132]
	mov DWORD PTR [edi+800], eax
	mov eax, DWORD PTR [esi+4128]
	mov DWORD PTR [edi+804], eax
	mov eax, DWORD PTR [esi+4124]
	mov DWORD PTR [edi+808], eax
	mov eax, DWORD PTR [esi+4120]
	mov DWORD PTR [edi+812], eax
	mov eax, DWORD PTR [esi+4116]
	mov DWORD PTR [edi+816], eax
	mov eax, DWORD PTR [esi+4112]
	mov DWORD PTR [edi+820], eax
	mov eax, DWORD PTR [esi+4108]
	mov DWORD PTR [edi+824], eax
	mov eax, DWORD PTR [esi+4104]
	mov DWORD PTR [edi+828], eax
	mov eax, DWORD PTR [esi+4100]
	mov DWORD PTR [edi+832], eax
	mov eax, DWORD PTR [esi+4096]
	mov DWORD PTR [edi+836], eax
	mov edx, edi
	add edx, 768
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [edi+416]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [edi+420]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [edi+424]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [edi+428]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [edi+432]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [edi+436]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [edi+440]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [edi+444]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [edi+448]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [edi+452]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [edi+456]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [edi+460]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [edi+464]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [edi+468]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [edi+472]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [edi+476]
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [edi+480]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [edi+484]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [edi+488]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [edi+492]
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [edi+496]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [edi+500]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [edi+504]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [edi+508]
	mov DWORD PTR [esi+124], eax
	add esi, 128
	sub ebp, 16
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 16
	jae 21b
20:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 8
	jb 22f
23:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [edi+444], eax
	mov esi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esi+4164]
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [esi+4160]
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [esi+4156]
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [esi+4152]
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [esi+4148]
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [esi+4144]
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [esi+4140]
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [esi+4136]
	mov DWORD PTR [edi+796], eax
	mov eax, DWORD PTR [esi+4132]
	mov DWORD PTR [edi+800], eax
	mov eax, DWORD PTR [esi+4128]
	mov DWORD PTR [edi+804], eax
	mov eax, DWORD PTR [esi+4124]
	mov DWORD PTR [edi+808], eax
	mov eax, DWORD PTR [esi+4120]
	mov DWORD PTR [edi+812], eax
	mov eax, DWORD PTR [esi+4116]
	mov DWORD PTR [edi+816], eax
	mov eax, DWORD PTR [esi+4112]
	mov DWORD PTR [edi+820], eax
	mov eax, DWORD PTR [esi+4108]
	mov DWORD PTR [edi+824], eax
	mov eax, DWORD PTR [esi+4104]
	mov DWORD PTR [edi+828], eax
	mov eax, DWORD PTR [esi+4100]
	mov DWORD PTR [edi+832], eax
	mov eax, DWORD PTR [esi+4096]
	mov DWORD PTR [edi+836], eax
	mov edx, edi
	add edx, 768
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [edi+416]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [edi+420]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [edi+424]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [edi+428]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [edi+432]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [edi+436]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [edi+440]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [edi+444]
	mov DWORD PTR [esi+60], eax
	add esi, 64
	sub ebp, 8
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 8
	jae 23b
22:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 4
	jb 24f
25:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+412], eax
	mov esi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esi+4164]
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [esi+4160]
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [esi+4156]
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [esi+4152]
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [esi+4148]
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [esi+4144]
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [esi+4140]
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [esi+4136]
	mov DWORD PTR [edi+796], eax
	mov eax, DWORD PTR [esi+4132]
	mov DWORD PTR [edi+800], eax
	mov eax, DWORD PTR [esi+4128]
	mov DWORD PTR [edi+804], eax
	mov eax, DWORD PTR [esi+4124]
	mov DWORD PTR [edi+808], eax
	mov eax, DWORD PTR [esi+4120]
	mov DWORD PTR [edi+812], eax
	mov eax, DWORD PTR [esi+4116]
	mov DWORD PTR [edi+816], eax
	mov eax, DWORD PTR [esi+4112]
	mov DWORD PTR [edi+820], eax
	mov eax, DWORD PTR [esi+4108]
	mov DWORD PTR [edi+824], eax
	mov eax, DWORD PTR [esi+4104]
	mov DWORD PTR [edi+828], eax
	mov eax, DWORD PTR [esi+4100]
	mov DWORD PTR [edi+832], eax
	mov eax, DWORD PTR [esi+4096]
	mov DWORD PTR [edi+836], eax
	mov edx, edi
	add edx, 768
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	add esi, 32
	sub ebp, 4
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 4
	jae 25b
24:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 2
	jb 26f
27:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+396], eax
	mov esi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esi+4164]
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [esi+4160]
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [esi+4156]
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [esi+4152]
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [esi+4148]
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [esi+4144]
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [esi+4140]
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [esi+4136]
	mov DWORD PTR [edi+796], eax
	mov eax, DWORD PTR [esi+4132]
	mov DWORD PTR [edi+800], eax
	mov eax, DWORD PTR [esi+4128]
	mov DWORD PTR [edi+804], eax
	mov eax, DWORD PTR [esi+4124]
	mov DWORD PTR [edi+808], eax
	mov eax, DWORD PTR [esi+4120]
	mov DWORD PTR [edi+812], eax
	mov eax, DWORD PTR [esi+4116]
	mov DWORD PTR [edi+816], eax
	mov eax, DWORD PTR [esi+4112]
	mov DWORD PTR [edi+820], eax
	mov eax, DWORD PTR [esi+4108]
	mov DWORD PTR [edi+824], eax
	mov eax, DWORD PTR [esi+4104]
	mov DWORD PTR [edi+828], eax
	mov eax, DWORD PTR [esi+4100]
	mov DWORD PTR [edi+832], eax
	mov eax, DWORD PTR [esi+4096]
	mov DWORD PTR [edi+836], eax
	mov edx, edi
	add edx, 768
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub ebp, 2
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	cmp ebp, 2
	jae 27b
26:
	mov eax, DWORD PTR [edi+868]
	test eax, eax
	je 28f
29:
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+388], eax
	mov esi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esi+4164]
	mov DWORD PTR [edi+768], eax
	mov eax, DWORD PTR [esi+4160]
	mov DWORD PTR [edi+772], eax
	mov eax, DWORD PTR [esi+4156]
	mov DWORD PTR [edi+776], eax
	mov eax, DWORD PTR [esi+4152]
	mov DWORD PTR [edi+780], eax
	mov eax, DWORD PTR [esi+4148]
	mov DWORD PTR [edi+784], eax
	mov eax, DWORD PTR [esi+4144]
	mov DWORD PTR [edi+788], eax
	mov eax, DWORD PTR [esi+4140]
	mov DWORD PTR [edi+792], eax
	mov eax, DWORD PTR [esi+4136]
	mov DWORD PTR [edi+796], eax
	mov eax, DWORD PTR [esi+4132]
	mov DWORD PTR [edi+800], eax
	mov eax, DWORD PTR [esi+4128]
	mov DWORD PTR [edi+804], eax
	mov eax, DWORD PTR [esi+4124]
	mov DWORD PTR [edi+808], eax
	mov eax, DWORD PTR [esi+4120]
	mov DWORD PTR [edi+812], eax
	mov eax, DWORD PTR [esi+4116]
	mov DWORD PTR [edi+816], eax
	mov eax, DWORD PTR [esi+4112]
	mov DWORD PTR [edi+820], eax
	mov eax, DWORD PTR [esi+4108]
	mov DWORD PTR [edi+824], eax
	mov eax, DWORD PTR [esi+4104]
	mov DWORD PTR [edi+828], eax
	mov eax, DWORD PTR [esi+4100]
	mov DWORD PTR [edi+832], eax
	mov eax, DWORD PTR [esi+4096]
	mov DWORD PTR [edi+836], eax
	mov edx, edi
	add edx, 768
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov ebp, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub ebp, 1
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], ebp
	jne 29b
28:
	mov ebx, DWORD PTR [edi+848]
	mov esi, DWORD PTR [edi+852]
	mov ebp, DWORD PTR [edi+860]
	mov edi, DWORD PTR [edi+856]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	movdqu XMMWORD PTR [esp+52], xmm0
	movdqu XMMWORD PTR [esp+68], xmm0
	movdqu XMMWORD PTR [esp+84], xmm0
	movdqu XMMWORD PTR [esp+100], xmm0
	movdqu XMMWORD PTR [esp+116], xmm0
	movdqu XMMWORD PTR [esp+132], xmm0
	movdqu XMMWORD PTR [esp+148], xmm0
	movdqu XMMWORD PTR [esp+164], xmm0
	movdqu XMMWORD PTR [esp+180], xmm0
	movdqu XMMWORD PTR [esp+196], xmm0
	movdqu XMMWORD PTR [esp+212], xmm0
	movdqu XMMWORD PTR [esp+228], xmm0
	movdqu XMMWORD PTR [esp+244], xmm0
	movdqu XMMWORD PTR [esp+260], xmm0
	movdqu XMMWORD PTR [esp+276], xmm0
	movdqu XMMWORD PTR [esp+292], xmm0
	movdqu XMMWORD PTR [esp+308], xmm0
	movdqu XMMWORD PTR [esp+324], xmm0
	movdqu XMMWORD PTR [esp+340], xmm0
	movdqu XMMWORD PTR [esp+356], xmm0
	movdqu XMMWORD PTR [esp+372], xmm0
	movdqu XMMWORD PTR [esp+388], xmm0
	movdqu XMMWORD PTR [esp+404], xmm0
	movdqu XMMWORD PTR [esp+420], xmm0
	movdqu XMMWORD PTR [esp+436], xmm0
	movdqu XMMWORD PTR [esp+452], xmm0
	movdqu XMMWORD PTR [esp+468], xmm0
	movdqu XMMWORD PTR [esp+484], xmm0
	movdqu XMMWORD PTR [esp+500], xmm0
	movdqu XMMWORD PTR [esp+516], xmm0
	movdqu XMMWORD PTR [esp+532], xmm0
	movdqu XMMWORD PTR [esp+548], xmm0
	movdqu XMMWORD PTR [esp+564], xmm0
	movdqu XMMWORD PTR [esp+580], xmm0
	movdqu XMMWORD PTR [esp+596], xmm0
	movdqu XMMWORD PTR [esp+612], xmm0
	movdqu XMMWORD PTR [esp+628], xmm0
	movdqu XMMWORD PTR [esp+644], xmm0
	movdqu XMMWORD PTR [esp+660], xmm0
	movdqu XMMWORD PTR [esp+676], xmm0
	movdqu XMMWORD PTR [esp+692], xmm0
	movdqu XMMWORD PTR [esp+708], xmm0
	movdqu XMMWORD PTR [esp+724], xmm0
	movdqu XMMWORD PTR [esp+740], xmm0
	movdqu XMMWORD PTR [esp+756], xmm0
	movdqu XMMWORD PTR [esp+772], xmm0
	movdqu XMMWORD PTR [esp+788], xmm0
	movdqu XMMWORD PTR [esp+804], xmm0
	movdqu XMMWORD PTR [esp+820], xmm0
	movdqu XMMWORD PTR [esp+836], xmm0
	movdqu XMMWORD PTR [esp+852], xmm0
	movdqu XMMWORD PTR [esp+868], xmm0
	movdqu XMMWORD PTR [esp+884], xmm0
	mov DWORD PTR [esp+900], ecx
	mov DWORD PTR [esp+904], ecx
	lea esp, [esp+912]
	lea esp, [esp-920]
	mov ecx, 0
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+916], ecx
	lea esp, [esp+920]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6

vg_blowfish_ecb_decrypt:
	lea esp, [esp-276]
	mov eax, DWORD PTR [esp+280]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+284]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+288]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov ebp, eax
	mov ecx, DWORD PTR [esp+8]
	mov DWORD PTR [ebp+32], ecx
	mov ecx, DWORD PTR [esp+12]
	mov DWORD PTR [ebp+36], ecx
	test ecx, ecx
	je 20f
21:
	mov ebx, DWORD PTR [ebp+32]
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [ebp+16], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [ebp+20], eax
	mov ebx, DWORD PTR [esp+4]
	add ebx, 4160
	mov DWORD PTR [ebp+28], ebx
22:
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx+4]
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
	mov ebx, DWORD PTR [esp+4]
23:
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
	mov ecx, DWORD PTR [esp+4]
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
	mov ebx, DWORD PTR [esp+4]
24:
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
	mov ecx, DWORD PTR [esp+4]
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
	mov esi, DWORD PTR [ebp+16]
	shr esi, 8
	and esi, 255
	mov edi, esi
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	mov ebx, DWORD PTR [esp+4]
25:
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
	mov ecx, DWORD PTR [esp+4]
	sub ecx, ebx
	cmp ecx, -256
	jne 25b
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
	mov ebx, DWORD PTR [esp+4]
26:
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
	mov ecx, DWORD PTR [esp+4]
	sub ecx, ebx
	cmp ecx, -256
	jne 26b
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
	sub ebx, 4
	mov DWORD PTR [ebp+28], ebx
	mov ecx, DWORD PTR [esp+4]
	sub ecx, ebx
	cmp ecx, -4096
	jne 22b
	mov ebx, DWORD PTR [ebp+28]
	mov ecx, DWORD PTR [ebx+4]
	xor ecx, DWORD PTR [ebp+16]
	mov eax, DWORD PTR [ebx]
	xor eax, DWORD PTR [ebp+20]
	mov DWORD PTR [ebp+16], eax
	mov DWORD PTR [ebp+20], ecx
	mov ebx, DWORD PTR [ebp+32]
	mov edx, DWORD PTR [ebp+36]
	mov eax, DWORD PTR [ebp+16]
	bswap eax
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [ebp+20]
	bswap eax
	mov DWORD PTR [ebx+4], eax
	add ebx, 8
	mov DWORD PTR [ebp+32], ebx
	sub edx, 1
	mov DWORD PTR [ebp+36], edx
	jne 21b
20:
	mov ebx, DWORD PTR [ebp]
	mov esi, DWORD PTR [ebp+4]
	mov edi, DWORD PTR [ebp+8]
	mov ebp, DWORD PTR [ebp+12]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+20], xmm0
	movdqu XMMWORD PTR [esp+36], xmm0
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	lea esp, [esp+276]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-276]
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	mov DWORD PTR [esp+272], ecx
	lea esp, [esp+276]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	ret
	.p2align 6
