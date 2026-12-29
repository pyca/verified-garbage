// The functions of `src/aes_gcm_siv.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_seal_aesni_pclmul:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 23f
	mov ecx, 64
23:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
24:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 24b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 25f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
28:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
25:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 29f
210:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
212:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 210b
29:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
216:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
213:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 217f
	mov ecx, 64
217:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
218:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 218b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 219f
	mov edx, DWORD PTR [esi+96]
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edi, DWORD PTR [esi+176]
	mov ebx, esi
	mov esi, DWORD PTR [esi+184]
	cmp edi, 96
	jb 220f
221:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	add edx, 1
	movd xmm1, edx
	por xmm1, xmm7
	add edx, 1
	movd xmm2, edx
	por xmm2, xmm7
	add edx, 1
	movd xmm3, edx
	por xmm3, xmm7
	add edx, 1
	movd xmm4, edx
	por xmm4, xmm7
	add edx, 1
	movd xmm5, edx
	por xmm5, xmm7
	add edx, 1
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	pxor xmm1, xmm6
	pxor xmm2, xmm6
	pxor xmm3, xmm6
	pxor xmm4, xmm6
	pxor xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 10
	je 222f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 12
	je 224f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	jmp 225f
224:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
225:
	jmp 223f
222:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
223:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	movdqu xmm7, XMMWORD PTR [esi+16]
	pxor xmm1, xmm7
	movdqu XMMWORD PTR [esi+16], xmm1
	movdqu xmm7, XMMWORD PTR [esi+32]
	pxor xmm2, xmm7
	movdqu XMMWORD PTR [esi+32], xmm2
	movdqu xmm7, XMMWORD PTR [esi+48]
	pxor xmm3, xmm7
	movdqu XMMWORD PTR [esi+48], xmm3
	movdqu xmm7, XMMWORD PTR [esi+64]
	pxor xmm4, xmm7
	movdqu XMMWORD PTR [esi+64], xmm4
	movdqu xmm7, XMMWORD PTR [esi+80]
	pxor xmm5, xmm7
	movdqu XMMWORD PTR [esi+80], xmm5
	add esi, 96
	sub edi, 96
	cmp edi, 96
	jae 221b
220:
	cmp edi, 16
	jb 226f
227:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	cmp ecx, 10
	je 228f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	cmp ecx, 12
	je 230f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	jmp 231f
230:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
231:
	jmp 229f
228:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
229:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	add edx, 1
	add esi, 16
	sub edi, 16
	cmp edi, 16
	jae 227b
226:
	mov eax, esi
	mov esi, ebx
	mov DWORD PTR [esi+96], edx
	mov DWORD PTR [esi+176], edi
	mov DWORD PTR [esi+184], eax
219:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 232f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+172]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
234:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 234b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_open_aesni_pclmul:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov edi, DWORD PTR [esi+172]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
	mov edx, DWORD PTR [esi+96]
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edi, DWORD PTR [esi+176]
	mov ebx, esi
	mov esi, DWORD PTR [esi+184]
	cmp edi, 96
	jb 22f
23:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	add edx, 1
	movd xmm1, edx
	por xmm1, xmm7
	add edx, 1
	movd xmm2, edx
	por xmm2, xmm7
	add edx, 1
	movd xmm3, edx
	por xmm3, xmm7
	add edx, 1
	movd xmm4, edx
	por xmm4, xmm7
	add edx, 1
	movd xmm5, edx
	por xmm5, xmm7
	add edx, 1
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	pxor xmm1, xmm6
	pxor xmm2, xmm6
	pxor xmm3, xmm6
	pxor xmm4, xmm6
	pxor xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 10
	je 24f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 12
	je 26f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	jmp 27f
26:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
27:
	jmp 25f
24:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
25:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	movdqu xmm7, XMMWORD PTR [esi+16]
	pxor xmm1, xmm7
	movdqu XMMWORD PTR [esi+16], xmm1
	movdqu xmm7, XMMWORD PTR [esi+32]
	pxor xmm2, xmm7
	movdqu XMMWORD PTR [esi+32], xmm2
	movdqu xmm7, XMMWORD PTR [esi+48]
	pxor xmm3, xmm7
	movdqu XMMWORD PTR [esi+48], xmm3
	movdqu xmm7, XMMWORD PTR [esi+64]
	pxor xmm4, xmm7
	movdqu XMMWORD PTR [esi+64], xmm4
	movdqu xmm7, XMMWORD PTR [esi+80]
	pxor xmm5, xmm7
	movdqu XMMWORD PTR [esi+80], xmm5
	add esi, 96
	sub edi, 96
	cmp edi, 96
	jae 23b
22:
	cmp edi, 16
	jb 28f
29:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	cmp ecx, 10
	je 210f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	cmp ecx, 12
	je 212f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	jmp 213f
212:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
213:
	jmp 211f
210:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
211:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	add edx, 1
	add esi, 16
	sub edi, 16
	cmp edi, 16
	jae 29b
28:
	mov eax, esi
	mov esi, ebx
	mov DWORD PTR [esi+96], edx
	mov DWORD PTR [esi+176], edi
	mov DWORD PTR [esi+184], eax
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 214f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
215:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 215b
214:
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 216f
217:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 218f
	mov ecx, 64
218:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
219:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 219b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 217b
216:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 220f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
221:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 221b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 222f
	mov ecx, 64
222:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
223:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 223b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
220:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 224f
225:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 226f
	mov ecx, 64
226:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
227:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 227b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 225b
224:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 228f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
229:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 229b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 230f
	mov ecx, 64
230:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
231:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 231b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
228:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 232f
	mov ecx, 64
232:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
233:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 233b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+240]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+244]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+248]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+252]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov ebx, 0
	sub ebx, eax
	mov ecx, DWORD PTR [esi+168]
	test ecx, ecx
	je 234f
	mov edi, DWORD PTR [esi+164]
	cmp ecx, 16
	jb 235f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
236:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 236b
	pxor xmm1, xmm1
235:
	cmp ecx, 4
	jb 237f
238:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 238b
237:
	test ecx, ecx
	je 239f
240:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 240b
239:
234:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
241:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 241b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_seal_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 23f
	mov ecx, 64
23:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
24:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 24b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 25f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
28:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
25:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 29f
210:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
212:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 210b
29:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
216:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
213:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 217f
	mov ecx, 64
217:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
218:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 218b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 219f
	mov edx, DWORD PTR [esi+96]
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edi, DWORD PTR [esi+176]
	mov ebx, esi
	mov esi, DWORD PTR [esi+184]
	cmp edi, 96
	jb 220f
221:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	add edx, 1
	movd xmm1, edx
	por xmm1, xmm7
	add edx, 1
	movd xmm2, edx
	por xmm2, xmm7
	add edx, 1
	movd xmm3, edx
	por xmm3, xmm7
	add edx, 1
	movd xmm4, edx
	por xmm4, xmm7
	add edx, 1
	movd xmm5, edx
	por xmm5, xmm7
	add edx, 1
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	pxor xmm1, xmm6
	pxor xmm2, xmm6
	pxor xmm3, xmm6
	pxor xmm4, xmm6
	pxor xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 10
	je 222f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 12
	je 224f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	jmp 225f
224:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
225:
	jmp 223f
222:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
223:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	movdqu xmm7, XMMWORD PTR [esi+16]
	pxor xmm1, xmm7
	movdqu XMMWORD PTR [esi+16], xmm1
	movdqu xmm7, XMMWORD PTR [esi+32]
	pxor xmm2, xmm7
	movdqu XMMWORD PTR [esi+32], xmm2
	movdqu xmm7, XMMWORD PTR [esi+48]
	pxor xmm3, xmm7
	movdqu XMMWORD PTR [esi+48], xmm3
	movdqu xmm7, XMMWORD PTR [esi+64]
	pxor xmm4, xmm7
	movdqu XMMWORD PTR [esi+64], xmm4
	movdqu xmm7, XMMWORD PTR [esi+80]
	pxor xmm5, xmm7
	movdqu XMMWORD PTR [esi+80], xmm5
	add esi, 96
	sub edi, 96
	cmp edi, 96
	jae 221b
220:
	cmp edi, 16
	jb 226f
227:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	cmp ecx, 10
	je 228f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	cmp ecx, 12
	je 230f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	jmp 231f
230:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
231:
	jmp 229f
228:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
229:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	add edx, 1
	add esi, 16
	sub edi, 16
	cmp edi, 16
	jae 227b
226:
	mov eax, esi
	mov esi, ebx
	mov DWORD PTR [esi+96], edx
	mov DWORD PTR [esi+176], edi
	mov DWORD PTR [esi+184], eax
219:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 232f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+172]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
234:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 234b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_open_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov edi, DWORD PTR [esi+172]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
	mov edx, DWORD PTR [esi+96]
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edi, DWORD PTR [esi+176]
	mov ebx, esi
	mov esi, DWORD PTR [esi+184]
	cmp edi, 96
	jb 22f
23:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	add edx, 1
	movd xmm1, edx
	por xmm1, xmm7
	add edx, 1
	movd xmm2, edx
	por xmm2, xmm7
	add edx, 1
	movd xmm3, edx
	por xmm3, xmm7
	add edx, 1
	movd xmm4, edx
	por xmm4, xmm7
	add edx, 1
	movd xmm5, edx
	por xmm5, xmm7
	add edx, 1
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	pxor xmm1, xmm6
	pxor xmm2, xmm6
	pxor xmm3, xmm6
	pxor xmm4, xmm6
	pxor xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 10
	je 24f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	cmp ecx, 12
	je 26f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	aesenc xmm1, xmm6
	aesenc xmm2, xmm6
	aesenc xmm3, xmm6
	aesenc xmm4, xmm6
	aesenc xmm5, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
	jmp 27f
26:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
27:
	jmp 25f
24:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
	aesenclast xmm1, xmm6
	aesenclast xmm2, xmm6
	aesenclast xmm3, xmm6
	aesenclast xmm4, xmm6
	aesenclast xmm5, xmm6
25:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	movdqu xmm7, XMMWORD PTR [esi+16]
	pxor xmm1, xmm7
	movdqu XMMWORD PTR [esi+16], xmm1
	movdqu xmm7, XMMWORD PTR [esi+32]
	pxor xmm2, xmm7
	movdqu XMMWORD PTR [esi+32], xmm2
	movdqu xmm7, XMMWORD PTR [esi+48]
	pxor xmm3, xmm7
	movdqu XMMWORD PTR [esi+48], xmm3
	movdqu xmm7, XMMWORD PTR [esi+64]
	pxor xmm4, xmm7
	movdqu XMMWORD PTR [esi+64], xmm4
	movdqu xmm7, XMMWORD PTR [esi+80]
	pxor xmm5, xmm7
	movdqu XMMWORD PTR [esi+80], xmm5
	add esi, 96
	sub edi, 96
	cmp edi, 96
	jae 23b
22:
	cmp edi, 16
	jb 28f
29:
	movdqu xmm7, XMMWORD PTR [ebx+96]
	movd xmm0, edx
	por xmm0, xmm7
	movdqu xmm6, XMMWORD PTR [eax]
	pxor xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+16]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+32]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+48]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+64]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+80]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+96]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+112]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+128]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+144]
	aesenc xmm0, xmm6
	cmp ecx, 10
	je 210f
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+176]
	aesenc xmm0, xmm6
	cmp ecx, 12
	je 212f
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+208]
	aesenc xmm0, xmm6
	movdqu xmm6, XMMWORD PTR [eax+224]
	aesenclast xmm0, xmm6
	jmp 213f
212:
	movdqu xmm6, XMMWORD PTR [eax+192]
	aesenclast xmm0, xmm6
213:
	jmp 211f
210:
	movdqu xmm6, XMMWORD PTR [eax+160]
	aesenclast xmm0, xmm6
211:
	movdqu xmm7, XMMWORD PTR [esi]
	pxor xmm0, xmm7
	movdqu XMMWORD PTR [esi], xmm0
	add edx, 1
	add esi, 16
	sub edi, 16
	cmp edi, 16
	jae 29b
28:
	mov eax, esi
	mov esi, ebx
	mov DWORD PTR [esi+96], edx
	mov DWORD PTR [esi+176], edi
	mov DWORD PTR [esi+184], eax
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 214f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
215:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 215b
214:
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 216f
217:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 218f
	mov ecx, 64
218:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
219:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 219b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 217b
216:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 220f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
221:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 221b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 222f
	mov ecx, 64
222:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
223:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 223b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
220:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 224f
225:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 226f
	mov ecx, 64
226:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
227:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 227b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 225b
224:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 228f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
229:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 229b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 230f
	mov ecx, 64
230:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
231:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 231b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
228:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 232f
	mov ecx, 64
232:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
233:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 233b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+240]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+244]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+248]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+252]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov ebx, 0
	sub ebx, eax
	mov ecx, DWORD PTR [esi+168]
	test ecx, ecx
	je 234f
	mov edi, DWORD PTR [esi+164]
	cmp ecx, 16
	jb 235f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
236:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 236b
	pxor xmm1, xmm1
235:
	cmp ecx, 4
	jb 237f
238:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 238b
237:
	test ecx, ecx
	je 239f
240:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 240b
239:
234:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
241:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 241b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_seal_ssse3_pclmul:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 23f
	mov ecx, 64
23:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
24:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 24b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 25f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
28:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
25:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 29f
210:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
212:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 210b
29:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
216:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
213:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 217f
	mov ecx, 64
217:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
218:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 218b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 219f
220:
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, DWORD PTR [esi+184]
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+96]
	add eax, 1
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 16
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+176]
	sub eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 220b
219:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 221f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+172]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_open_ssse3_pclmul:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov edi, DWORD PTR [esi+172]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, DWORD PTR [esi+184]
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+96]
	add eax, 1
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 16
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+176]
	sub eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
23:
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 25f
26:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
28:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 26b
25:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
212:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
29:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 213f
214:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
216:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 214b
213:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 219f
	mov ecx, 64
219:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
220:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 220b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
217:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 221f
	mov ecx, 64
221:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
	mov eax, 66051
	movd xmm0, eax
	pslldq xmm0, 4
	mov eax, 67438087
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 134810123
	movd xmm5, eax
	por xmm0, xmm5
	pslldq xmm0, 4
	mov eax, 202182159
	movd xmm5, eax
	por xmm0, xmm5
222:
	movdqu xmm7, XMMWORD PTR [edi]
	pshufb xmm7, xmm0
	movdqu XMMWORD PTR [edx], xmm7
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 222b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+240]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+244]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+248]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+252]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov ebx, 0
	sub ebx, eax
	mov ecx, DWORD PTR [esi+168]
	test ecx, ecx
	je 223f
	mov edi, DWORD PTR [esi+164]
	cmp ecx, 16
	jb 224f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
225:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 225b
	pxor xmm1, xmm1
224:
	cmp ecx, 4
	jb 226f
227:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 227b
226:
	test ecx, ecx
	je 228f
229:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 229b
228:
223:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
230:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 230b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_seal_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 23f
	mov ecx, 64
23:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
24:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 24b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 25f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
28:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
25:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 29f
210:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
212:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 210b
29:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
216:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
213:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 217f
	mov ecx, 64
217:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
218:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 218b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 219f
220:
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, DWORD PTR [esi+184]
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+96]
	add eax, 1
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 16
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+176]
	sub eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 220b
219:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 221f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+172]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_open_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov edi, DWORD PTR [esi+172]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, DWORD PTR [esi+184]
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+96]
	add eax, 1
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 16
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+176]
	sub eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
23:
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 25f
26:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
28:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 26b
25:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
212:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
29:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 213f
214:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
216:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 214b
213:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 219f
	mov ecx, 64
219:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
220:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 220b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
217:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 221f
	mov ecx, 64
221:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
222:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 222b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+240]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+244]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+248]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+252]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov ebx, 0
	sub ebx, eax
	mov ecx, DWORD PTR [esi+168]
	test ecx, ecx
	je 223f
	mov edi, DWORD PTR [esi+164]
	cmp ecx, 16
	jb 224f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
225:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 225b
	pxor xmm1, xmm1
224:
	cmp ecx, 4
	jb 226f
227:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 227b
226:
	test ecx, ecx
	je 228f
229:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 229b
228:
223:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
230:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 230b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_seal:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 23f
	mov ecx, 64
23:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
24:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 24b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 25f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
28:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
25:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 29f
210:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
212:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 210b
29:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
216:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
213:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 217f
	mov ecx, 64
217:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
218:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 218b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 219f
220:
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, DWORD PTR [esi+184]
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+96]
	add eax, 1
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 16
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+176]
	sub eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 220b
219:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 221f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+172]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_gcm_siv_open:
	push ebp
	mov ebp, esp
	lea esp, [esp-44]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	lea esp, [esp-2856]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2860]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2864]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2868]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2872]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2876]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2880]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2884]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2888]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov edi, DWORD PTR [esi+172]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, 0
	mov DWORD PTR [esi+180], eax
20:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [eax]
	mov edx, DWORD PTR [eax+4]
	mov ebx, DWORD PTR [eax+8]
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov eax, DWORD PTR [esi+180]
	mov DWORD PTR [esi+112], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, DWORD PTR [esi+180]
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, esi
	mov eax, DWORD PTR [esi+224]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+228]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+180]
	add eax, 1
	mov DWORD PTR [esi+180], eax
	mov ecx, DWORD PTR [esi+148]
	shr ecx, 1
	sub ecx, 1
	cmp eax, ecx
	jne 20b
	mov eax, esi
	add eax, 32
	mov ecx, DWORD PTR [esi+148]
	sub ecx, 6
	add ecx, ecx
	add ecx, ecx
	mov edx, esi
	add edx, 512
	add esi, 768
	push esi
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+16]
	shr eax, 1
	mov ecx, DWORD PTR [esi+20]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+20]
	shr eax, 1
	mov ecx, DWORD PTR [esi+24]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+24]
	shr eax, 1
	mov ecx, DWORD PTR [esi+28]
	and ecx, 1
	ror ecx, 1
	or eax, ecx
	bswap eax
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+28]
	shr eax, 1
	mov ecx, DWORD PTR [esi+16]
	and ecx, 1
	mov edx, 0
	sub edx, ecx
	and edx, -520093696
	xor eax, edx
	bswap eax
	mov DWORD PTR [esi+64], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	or eax, -2147483648
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 21f
22:
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, DWORD PTR [esi+184]
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi+96]
	add eax, 1
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 16
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+176]
	sub eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 22b
21:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 224
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov edx, esi
	add edx, 224
	mov edi, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [esi+176]
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
23:
	mov eax, DWORD PTR [esi+156]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 25f
26:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 27f
	mov ecx, 64
27:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
28:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 28b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 26b
25:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 211f
	mov ecx, 64
211:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
212:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 212b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
29:
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	je 213f
214:
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 215f
	mov ecx, 64
215:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
216:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 216b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	jne 214b
213:
	mov ecx, DWORD PTR [esi+176]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+224], eax
	mov DWORD PTR [esi+228], eax
	mov DWORD PTR [esi+232], eax
	mov DWORD PTR [esi+236], eax
	mov edi, DWORD PTR [esi+184]
	mov edx, esi
	add edx, 224
	mov ecx, DWORD PTR [esi+176]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 219f
	mov ecx, 64
219:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
220:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 220b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
217:
	mov eax, DWORD PTR [esi+160]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+224], eax
	mov eax, DWORD PTR [esi+160]
	shr eax, 29
	mov DWORD PTR [esi+228], eax
	mov eax, DWORD PTR [esi+168]
	add eax, eax
	add eax, eax
	add eax, eax
	mov DWORD PTR [esi+232], eax
	mov eax, DWORD PTR [esi+168]
	shr eax, 29
	mov DWORD PTR [esi+236], eax
	mov eax, esi
	add eax, 224
	mov DWORD PTR [esi+184], eax
	mov eax, 16
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	cmp ecx, 64
	jb 221f
	mov ecx, 64
221:
	mov DWORD PTR [esi+180], ecx
	mov edx, esi
	add edx, 768
	mov edi, DWORD PTR [esi+184]
222:
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [edx+12], eax
	add edi, 16
	add edx, 16
	sub ecx, 1
	jne 222b
	mov DWORD PTR [esi+184], edi
	mov edi, DWORD PTR [esi+180]
	mov eax, edi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [esi+176]
	sub ecx, eax
	mov DWORD PTR [esi+176], ecx
	mov eax, esi
	add eax, 64
	mov edx, esi
	add edx, 80
	mov ebx, esi
	add ebx, 768
	add esi, 1792
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 1792
	mov ecx, DWORD PTR [esi+176]
	shr ecx, 4
	test ecx, ecx
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [ecx]
	mov ebx, DWORD PTR [ecx+4]
	mov edi, DWORD PTR [ecx+8]
	mov eax, DWORD PTR [esi+92]
	bswap eax
	xor eax, edx
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+88]
	bswap eax
	xor eax, ebx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+84]
	bswap eax
	xor eax, edi
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+80]
	bswap eax
	and eax, 2147483647
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [esi+124], eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov eax, esi
	add eax, 512
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 240
	mov edi, 1
	add esi, 768
	push ebx
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_ctr32_to}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 768
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+240]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+244]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+248]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+252]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov ebx, 0
	sub ebx, eax
	mov ecx, DWORD PTR [esi+168]
	test ecx, ecx
	je 223f
	mov edi, DWORD PTR [esi+164]
	cmp ecx, 16
	jb 224f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
225:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 225b
	pxor xmm1, xmm1
224:
	cmp ecx, 4
	jb 226f
227:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 227b
226:
	test ecx, ecx
	je 228f
229:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 229b
228:
223:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2856]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2888]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2880], ecx
	mov DWORD PTR [esp+2884], ecx
	mov ecx, esp
	add ecx, 2880
230:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 230b
	mov ecx, 0
	lea esp, [esp+2888]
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
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
