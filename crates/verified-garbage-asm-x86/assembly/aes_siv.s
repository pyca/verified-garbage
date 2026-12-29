// The functions of `src/aes_siv.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_siv_init_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-2580]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 1
	mov edx, DWORD PTR [esp+12]
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 3
	add ecx, 6
	mov edx, eax
	add edx, 240
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_subkeys_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 1
	mov eax, DWORD PTR [esp+4]
	add eax, ecx
	mov edx, DWORD PTR [esp+12]
	add edx, 272
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2580]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2632]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov ecx, esp
	add ecx, 2624
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2632]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_encrypt_aesni:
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
	lea esp, [esp-2612]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, 0
	mov DWORD PTR [esi+2560], eax
	mov DWORD PTR [esi+2564], eax
	mov DWORD PTR [esi+2568], eax
	mov DWORD PTR [esi+2572], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 2560
	mov ebx, esi
	add ebx, 16
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+188]
	test eax, eax
	je 20f
21:
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [esi+200], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [esi+204], ecx
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov ecx, 0
	mov eax, DWORD PTR [esi+204]
	test eax, eax
	je 22f
	mov ecx, eax
	sub ecx, 1
	and ecx, -16
22:
	mov DWORD PTR [esi+208], ecx
	mov edi, ecx
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, DWORD PTR [esi+200]
	add ebx, DWORD PTR [esi+208]
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, esi
	add ebx, 2560
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 2560
	mov edx, esi
	add edx, 2560
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 8
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+188]
	sub eax, 1
	mov DWORD PTR [esi+188], eax
	jne 21b
20:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 16
	jb 23f
	mov eax, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 25f
	mov eax, ecx
	sub eax, 1
	and eax, -16
	sub eax, 16
25:
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+200]
	add edi, eax
	sub ecx, eax
	mov edx, esi
	add edx, 32
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	sub edx, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+2560]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+2564]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+2568]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [esi+2572]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov edi, DWORD PTR [esi+208]
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov edi, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 27f
	mov edi, 1
27:
	mov DWORD PTR [esi+212], edi
	mov ebx, esi
	add ebx, 32
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+212]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	sub edi, eax
	mov ebx, esi
	add ebx, 32
	add ebx, eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	jmp 24f
23:
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov edi, DWORD PTR [esi+200]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+204]
	test ecx, ecx
	je 28f
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
28:
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	mov eax, 128
	mov BYTE PTR [edx+32], al
	mov eax, DWORD PTR [esi+2560]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+2564]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+2568]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+2572]
	mov DWORD PTR [esi+172], eax
	mov ebx, esi
	add ebx, 160
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 160
	mov edx, esi
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [edx+32]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [edx+36]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [edx+40]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [edx+44]
	mov DWORD PTR [edx+44], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
24:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	and eax, -129
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	and eax, -129
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+196]
	shr edi, 4
	test edi, edi
	je 210f
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+192]
	add esi, 256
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
	sub esi, 256
210:
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 256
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
	sub esi, 256
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	mov edx, esi
	add edx, 80
	mov edi, DWORD PTR [esi+192]
	add edi, DWORD PTR [esi+196]
	sub edi, ecx
212:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
211:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esp+28]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2612]
	pxor xmm0, xmm0
	lea esp, [esp-2672]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	mov ecx, esp
	add ecx, 2624
213:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 213b
	mov ecx, 0
	lea esp, [esp+2672]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_decrypt_aesni:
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
	lea esp, [esp-2612]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, 0
	mov DWORD PTR [esi+2560], eax
	mov DWORD PTR [esi+2564], eax
	mov DWORD PTR [esi+2568], eax
	mov DWORD PTR [esi+2572], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 2560
	mov ebx, esi
	add ebx, 16
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+188]
	test eax, eax
	je 20f
21:
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [esi+200], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [esi+204], ecx
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov ecx, 0
	mov eax, DWORD PTR [esi+204]
	test eax, eax
	je 22f
	mov ecx, eax
	sub ecx, 1
	and ecx, -16
22:
	mov DWORD PTR [esi+208], ecx
	mov edi, ecx
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, DWORD PTR [esi+200]
	add ebx, DWORD PTR [esi+208]
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, esi
	add ebx, 2560
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 2560
	mov edx, esi
	add edx, 2560
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 8
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+188]
	sub eax, 1
	mov DWORD PTR [esi+188], eax
	jne 21b
20:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov edi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	and eax, -129
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	and eax, -129
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+196]
	shr edi, 4
	test edi, edi
	je 23f
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+192]
	add esi, 256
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
	sub esi, 256
23:
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	je 24f
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 256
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
	sub esi, 256
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	mov edx, esi
	add edx, 80
	mov edi, DWORD PTR [esi+192]
	add edi, DWORD PTR [esi+196]
	sub edi, ecx
25:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
24:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 16
	jb 26f
	mov eax, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 28f
	mov eax, ecx
	sub eax, 1
	and eax, -16
	sub eax, 16
28:
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+200]
	add edi, eax
	sub ecx, eax
	mov edx, esi
	add edx, 32
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	sub edx, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+2560]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+2564]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+2568]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [esi+2572]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov edi, DWORD PTR [esi+208]
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov edi, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 210f
	mov edi, 1
210:
	mov DWORD PTR [esi+212], edi
	mov ebx, esi
	add ebx, 32
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+212]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	sub edi, eax
	mov ebx, esi
	add ebx, 32
	add ebx, eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	jmp 27f
26:
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov edi, DWORD PTR [esi+200]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+204]
	test ecx, ecx
	je 211f
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
211:
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	mov eax, 128
	mov BYTE PTR [edx+32], al
	mov eax, DWORD PTR [esi+2560]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+2564]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+2568]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+2572]
	mov DWORD PTR [esi+172], eax
	mov ebx, esi
	add ebx, 160
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 160
	mov edx, esi
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [edx+32]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [edx+36]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [edx+40]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [edx+44]
	mov DWORD PTR [edx+44], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 32
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
27:
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+112]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+116]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+120]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+124]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [esi+216], eax
	mov ecx, DWORD PTR [esi+196]
	test ecx, ecx
	je 213f
	mov ebx, 0
	sub ebx, DWORD PTR [esi+216]
	mov edi, DWORD PTR [esi+192]
	cmp ecx, 16
	jb 214f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
215:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 215b
	pxor xmm1, xmm1
214:
	cmp ecx, 4
	jb 216f
217:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 217b
216:
	test ecx, ecx
	je 218f
219:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 219b
218:
213:
	mov eax, DWORD PTR [esi+216]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2612]
	pxor xmm0, xmm0
	lea esp, [esp-2672]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	mov ecx, esp
	add ecx, 2624
220:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 220b
	mov ecx, 0
	lea esp, [esp+2672]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_init_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-2580]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 1
	mov edx, DWORD PTR [esp+12]
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 3
	add ecx, 6
	mov edx, eax
	add edx, 240
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_subkeys_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 1
	mov eax, DWORD PTR [esp+4]
	add eax, ecx
	mov edx, DWORD PTR [esp+12]
	add edx, 272
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2580]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2632]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov ecx, esp
	add ecx, 2624
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2632]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_encrypt_ssse3:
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
	lea esp, [esp-2612]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, 0
	mov DWORD PTR [esi+2560], eax
	mov DWORD PTR [esi+2564], eax
	mov DWORD PTR [esi+2568], eax
	mov DWORD PTR [esi+2572], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 2560
	mov ebx, esi
	add ebx, 16
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+188]
	test eax, eax
	je 20f
21:
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [esi+200], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [esi+204], ecx
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov ecx, 0
	mov eax, DWORD PTR [esi+204]
	test eax, eax
	je 22f
	mov ecx, eax
	sub ecx, 1
	and ecx, -16
22:
	mov DWORD PTR [esi+208], ecx
	mov edi, ecx
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, DWORD PTR [esi+200]
	add ebx, DWORD PTR [esi+208]
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, esi
	add ebx, 2560
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 2560
	mov edx, esi
	add edx, 2560
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 8
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+188]
	sub eax, 1
	mov DWORD PTR [esi+188], eax
	jne 21b
20:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 16
	jb 23f
	mov eax, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 25f
	mov eax, ecx
	sub eax, 1
	and eax, -16
	sub eax, 16
25:
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+200]
	add edi, eax
	sub ecx, eax
	mov edx, esi
	add edx, 32
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	sub edx, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+2560]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+2564]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+2568]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [esi+2572]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov edi, DWORD PTR [esi+208]
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov edi, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 27f
	mov edi, 1
27:
	mov DWORD PTR [esi+212], edi
	mov ebx, esi
	add ebx, 32
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+212]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	sub edi, eax
	mov ebx, esi
	add ebx, 32
	add ebx, eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	jmp 24f
23:
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov edi, DWORD PTR [esi+200]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+204]
	test ecx, ecx
	je 28f
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
28:
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	mov eax, 128
	mov BYTE PTR [edx+32], al
	mov eax, DWORD PTR [esi+2560]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+2564]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+2568]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+2572]
	mov DWORD PTR [esi+172], eax
	mov ebx, esi
	add ebx, 160
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 160
	mov edx, esi
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [edx+32]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [edx+36]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [edx+40]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [edx+44]
	mov DWORD PTR [edx+44], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
24:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	and eax, -129
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	and eax, -129
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+196]
	shr edi, 4
	test edi, edi
	je 210f
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+192]
	add esi, 256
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
	sub esi, 256
210:
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 256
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
	sub esi, 256
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	mov edx, esi
	add edx, 80
	mov edi, DWORD PTR [esi+192]
	add edi, DWORD PTR [esi+196]
	sub edi, ecx
212:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
211:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esp+28]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2612]
	pxor xmm0, xmm0
	lea esp, [esp-2672]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	mov ecx, esp
	add ecx, 2624
213:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 213b
	mov ecx, 0
	lea esp, [esp+2672]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_decrypt_ssse3:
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
	lea esp, [esp-2612]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, 0
	mov DWORD PTR [esi+2560], eax
	mov DWORD PTR [esi+2564], eax
	mov DWORD PTR [esi+2568], eax
	mov DWORD PTR [esi+2572], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 2560
	mov ebx, esi
	add ebx, 16
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+188]
	test eax, eax
	je 20f
21:
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [esi+200], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [esi+204], ecx
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov ecx, 0
	mov eax, DWORD PTR [esi+204]
	test eax, eax
	je 22f
	mov ecx, eax
	sub ecx, 1
	and ecx, -16
22:
	mov DWORD PTR [esi+208], ecx
	mov edi, ecx
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, DWORD PTR [esi+200]
	add ebx, DWORD PTR [esi+208]
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, esi
	add ebx, 2560
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 2560
	mov edx, esi
	add edx, 2560
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 8
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+188]
	sub eax, 1
	mov DWORD PTR [esi+188], eax
	jne 21b
20:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov edi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	and eax, -129
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	and eax, -129
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+196]
	shr edi, 4
	test edi, edi
	je 23f
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+192]
	add esi, 256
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
	sub esi, 256
23:
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	je 24f
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 256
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
	sub esi, 256
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	mov edx, esi
	add edx, 80
	mov edi, DWORD PTR [esi+192]
	add edi, DWORD PTR [esi+196]
	sub edi, ecx
25:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
24:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 16
	jb 26f
	mov eax, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 28f
	mov eax, ecx
	sub eax, 1
	and eax, -16
	sub eax, 16
28:
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+200]
	add edi, eax
	sub ecx, eax
	mov edx, esi
	add edx, 32
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	sub edx, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+2560]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+2564]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+2568]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [esi+2572]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov edi, DWORD PTR [esi+208]
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov edi, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 210f
	mov edi, 1
210:
	mov DWORD PTR [esi+212], edi
	mov ebx, esi
	add ebx, 32
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+212]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	sub edi, eax
	mov ebx, esi
	add ebx, 32
	add ebx, eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	jmp 27f
26:
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov edi, DWORD PTR [esi+200]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+204]
	test ecx, ecx
	je 211f
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
211:
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	mov eax, 128
	mov BYTE PTR [edx+32], al
	mov eax, DWORD PTR [esi+2560]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+2564]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+2568]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+2572]
	mov DWORD PTR [esi+172], eax
	mov ebx, esi
	add ebx, 160
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 160
	mov edx, esi
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [edx+32]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [edx+36]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [edx+40]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [edx+44]
	mov DWORD PTR [edx+44], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 32
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
27:
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+112]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+116]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+120]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+124]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [esi+216], eax
	mov ecx, DWORD PTR [esi+196]
	test ecx, ecx
	je 213f
	mov ebx, 0
	sub ebx, DWORD PTR [esi+216]
	mov edi, DWORD PTR [esi+192]
	cmp ecx, 16
	jb 214f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
215:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 215b
	pxor xmm1, xmm1
214:
	cmp ecx, 4
	jb 216f
217:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 217b
216:
	test ecx, ecx
	je 218f
219:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 219b
218:
213:
	mov eax, DWORD PTR [esi+216]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2612]
	pxor xmm0, xmm0
	lea esp, [esp-2672]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	mov ecx, esp
	add ecx, 2624
220:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 220b
	mov ecx, 0
	lea esp, [esp+2672]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_init:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-2580]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2588]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2592]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 1
	mov edx, DWORD PTR [esp+12]
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 3
	add ecx, 6
	mov edx, eax
	add edx, 240
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_subkeys}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+8]
	shr ecx, 1
	mov eax, DWORD PTR [esp+4]
	add eax, ecx
	mov edx, DWORD PTR [esp+12]
	add edx, 272
	mov ebx, DWORD PTR [esp+16]
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_expand_key_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2580]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2632]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2624], ecx
	mov DWORD PTR [esp+2628], ecx
	mov ecx, esp
	add ecx, 2624
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2632]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_encrypt:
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
	lea esp, [esp-2612]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, 0
	mov DWORD PTR [esi+2560], eax
	mov DWORD PTR [esi+2564], eax
	mov DWORD PTR [esi+2568], eax
	mov DWORD PTR [esi+2572], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 2560
	mov ebx, esi
	add ebx, 16
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+188]
	test eax, eax
	je 20f
21:
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [esi+200], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [esi+204], ecx
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov ecx, 0
	mov eax, DWORD PTR [esi+204]
	test eax, eax
	je 22f
	mov ecx, eax
	sub ecx, 1
	and ecx, -16
22:
	mov DWORD PTR [esi+208], ecx
	mov edi, ecx
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, DWORD PTR [esi+200]
	add ebx, DWORD PTR [esi+208]
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, esi
	add ebx, 2560
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 2560
	mov edx, esi
	add edx, 2560
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 8
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+188]
	sub eax, 1
	mov DWORD PTR [esi+188], eax
	jne 21b
20:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 16
	jb 23f
	mov eax, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 25f
	mov eax, ecx
	sub eax, 1
	and eax, -16
	sub eax, 16
25:
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+200]
	add edi, eax
	sub ecx, eax
	mov edx, esi
	add edx, 32
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	sub edx, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+2560]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+2564]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+2568]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [esi+2572]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov edi, DWORD PTR [esi+208]
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov edi, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 27f
	mov edi, 1
27:
	mov DWORD PTR [esi+212], edi
	mov ebx, esi
	add ebx, 32
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+212]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	sub edi, eax
	mov ebx, esi
	add ebx, 32
	add ebx, eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	jmp 24f
23:
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov edi, DWORD PTR [esi+200]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+204]
	test ecx, ecx
	je 28f
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
28:
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	mov eax, 128
	mov BYTE PTR [edx+32], al
	mov eax, DWORD PTR [esi+2560]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+2564]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+2568]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+2572]
	mov DWORD PTR [esi+172], eax
	mov ebx, esi
	add ebx, 160
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 160
	mov edx, esi
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [edx+32]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [edx+36]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [edx+40]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [edx+44]
	mov DWORD PTR [edx+44], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
24:
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	and eax, -129
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	and eax, -129
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+196]
	shr edi, 4
	test edi, edi
	je 210f
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+192]
	add esi, 256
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
	sub esi, 256
210:
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 256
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
	sub esi, 256
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	mov edx, esi
	add edx, 80
	mov edi, DWORD PTR [esi+192]
	add edi, DWORD PTR [esi+196]
	sub edi, ecx
212:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
211:
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esp+28]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2612]
	pxor xmm0, xmm0
	lea esp, [esp-2672]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	mov ecx, esp
	add ecx, 2624
213:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 213b
	mov ecx, 0
	lea esp, [esp+2672]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_siv_decrypt:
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
	lea esp, [esp-2612]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+196], eax
	mov eax, 0
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], eax
	mov DWORD PTR [esi+24], eax
	mov DWORD PTR [esi+28], eax
	mov eax, 0
	mov DWORD PTR [esi+2560], eax
	mov DWORD PTR [esi+2564], eax
	mov DWORD PTR [esi+2568], eax
	mov DWORD PTR [esi+2572], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 2560
	mov ebx, esi
	add ebx, 16
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+188]
	test eax, eax
	je 20f
21:
	mov eax, DWORD PTR [esi+184]
	mov ecx, DWORD PTR [eax]
	mov DWORD PTR [esi+200], ecx
	mov ecx, DWORD PTR [eax+4]
	mov DWORD PTR [esi+204], ecx
	mov eax, 0
	mov DWORD PTR [esi+144], eax
	mov DWORD PTR [esi+148], eax
	mov DWORD PTR [esi+152], eax
	mov DWORD PTR [esi+156], eax
	mov ecx, 0
	mov eax, DWORD PTR [esi+204]
	test eax, eax
	je 22f
	mov ecx, eax
	sub ecx, 1
	and ecx, -16
22:
	mov DWORD PTR [esi+208], ecx
	mov edi, ecx
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, DWORD PTR [esi+200]
	add ebx, DWORD PTR [esi+208]
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 144
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov ebx, esi
	add ebx, 2560
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 2560
	mov edx, esi
	add edx, 2560
	mov eax, DWORD PTR [esi+144]
	xor eax, DWORD PTR [edx]
	mov DWORD PTR [edx], eax
	mov eax, DWORD PTR [esi+148]
	xor eax, DWORD PTR [edx+4]
	mov DWORD PTR [edx+4], eax
	mov eax, DWORD PTR [esi+152]
	xor eax, DWORD PTR [edx+8]
	mov DWORD PTR [edx+8], eax
	mov eax, DWORD PTR [esi+156]
	xor eax, DWORD PTR [edx+12]
	mov DWORD PTR [edx+12], eax
	mov eax, DWORD PTR [esi+184]
	add eax, 8
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [esi+188]
	sub eax, 1
	mov DWORD PTR [esi+188], eax
	jne 21b
20:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov edi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov ebx, DWORD PTR [edi+12]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+8]
	and eax, -129
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+12]
	and eax, -129
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+196]
	shr edi, 4
	test edi, edi
	je 23f
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+192]
	add esi, 256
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
	sub esi, 256
23:
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	je 24f
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+176]
	add eax, 272
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 256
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
	sub esi, 256
	mov ecx, DWORD PTR [esi+196]
	and ecx, 15
	mov edx, esi
	add edx, 80
	mov edi, DWORD PTR [esi+192]
	add edi, DWORD PTR [esi+196]
	sub edi, ecx
25:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
24:
	mov eax, DWORD PTR [esi+192]
	mov DWORD PTR [esi+200], eax
	mov eax, DWORD PTR [esi+196]
	mov DWORD PTR [esi+204], eax
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 16
	jb 26f
	mov eax, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 28f
	mov eax, ecx
	sub eax, 1
	and eax, -16
	sub eax, 16
28:
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+200]
	add edi, eax
	sub ecx, eax
	mov edx, esi
	add edx, 32
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	sub edx, DWORD PTR [esi+208]
	mov eax, DWORD PTR [esi+2560]
	xor eax, DWORD PTR [edx+16]
	mov DWORD PTR [edx+16], eax
	mov eax, DWORD PTR [esi+2564]
	xor eax, DWORD PTR [edx+20]
	mov DWORD PTR [edx+20], eax
	mov eax, DWORD PTR [esi+2568]
	xor eax, DWORD PTR [edx+24]
	mov DWORD PTR [edx+24], eax
	mov eax, DWORD PTR [esi+2572]
	xor eax, DWORD PTR [edx+28]
	mov DWORD PTR [edx+28], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov edi, DWORD PTR [esi+208]
	shr edi, 4
	mov ebx, DWORD PTR [esi+200]
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov edi, 0
	mov ecx, DWORD PTR [esi+204]
	cmp ecx, 17
	jb 210f
	mov edi, 1
210:
	mov DWORD PTR [esi+212], edi
	mov ebx, esi
	add ebx, 32
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_update}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	mov eax, DWORD PTR [esi+212]
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov edi, DWORD PTR [esi+204]
	sub edi, DWORD PTR [esi+208]
	sub edi, eax
	mov ebx, esi
	add ebx, 32
	add ebx, eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
	jmp 27f
26:
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov edi, DWORD PTR [esi+200]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+204]
	test ecx, ecx
	je 211f
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
211:
	mov edx, esi
	add edx, DWORD PTR [esi+204]
	mov eax, 128
	mov BYTE PTR [edx+32], al
	mov eax, DWORD PTR [esi+2560]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esi+2564]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esi+2568]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esi+2572]
	mov DWORD PTR [esi+172], eax
	mov ebx, esi
	add ebx, 160
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov esi, DWORD PTR [ebx+12]
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	add esi, esi
	adc edx, edx
	adc ecx, ecx
	adc eax, eax
	sbb edi, edi
	and edi, 135
	xor esi, edi
	bswap eax
	bswap ecx
	bswap edx
	bswap esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], esi
	mov esi, ebx
	sub esi, 160
	mov edx, esi
	mov eax, DWORD PTR [esi+160]
	xor eax, DWORD PTR [edx+32]
	mov DWORD PTR [edx+32], eax
	mov eax, DWORD PTR [esi+164]
	xor eax, DWORD PTR [edx+36]
	mov DWORD PTR [edx+36], eax
	mov eax, DWORD PTR [esi+168]
	xor eax, DWORD PTR [edx+40]
	mov DWORD PTR [edx+40], eax
	mov eax, DWORD PTR [esi+172]
	xor eax, DWORD PTR [edx+44]
	mov DWORD PTR [edx+44], eax
	mov eax, 0
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], eax
	mov DWORD PTR [esi+120], eax
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [esi+176]
	mov ecx, DWORD PTR [esi+180]
	mov edx, esi
	add edx, 112
	mov ebx, esi
	add ebx, 32
	mov edi, 16
	add esi, 256
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_cmac_aes_finalize}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 256
27:
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+112]
	mov ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+116]
	or eax, ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+120]
	or eax, ecx
	mov ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+124]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [esi+216], eax
	mov ecx, DWORD PTR [esi+196]
	test ecx, ecx
	je 213f
	mov ebx, 0
	sub ebx, DWORD PTR [esi+216]
	mov edi, DWORD PTR [esi+192]
	cmp ecx, 16
	jb 214f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
215:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 215b
	pxor xmm1, xmm1
214:
	cmp ecx, 4
	jb 216f
217:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 217b
216:
	test ecx, ecx
	je 218f
219:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 219b
218:
213:
	mov eax, DWORD PTR [esi+216]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2612]
	pxor xmm0, xmm0
	lea esp, [esp-2672]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	movdqu XMMWORD PTR [esp+2656], xmm0
	mov ecx, esp
	add ecx, 2624
220:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 220b
	mov ecx, 0
	lea esp, [esp+2672]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
