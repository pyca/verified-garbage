// The functions of `src/aes_xts.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_xts_encrypt_unit_aesni:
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
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2208], ebx
	mov DWORD PTR [eax+2212], esi
	mov DWORD PTR [eax+2216], edi
	mov esi, eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [ecx]
	mov DWORD PTR [esi+2176], edx
	mov edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi+2180], edx
	mov edx, DWORD PTR [ecx+8]
	mov DWORD PTR [esi+2184], edx
	mov edx, DWORD PTR [ecx+12]
	mov DWORD PTR [esi+2188], edx
	mov eax, 0
	mov DWORD PTR [esi+2192], eax
	mov DWORD PTR [esi+2196], eax
	mov DWORD PTR [esi+2200], eax
	mov DWORD PTR [esi+2204], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov ebx, esi
	add ebx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+24]
	and esi, 15
	je 20f
	mov ecx, DWORD PTR [esp+24]
	and ecx, 15
	mov edx, DWORD PTR [esp+24]
	sub edx, ecx
	add edx, DWORD PTR [esp+20]
	sub edx, 16
21:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edx+16]
	mov BYTE PTR [edx], bl
	mov BYTE PTR [edx+16], al
	add edx, 1
	sub ecx, 1
	jne 21b
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2208]
	mov esi, DWORD PTR [eax+2212]
	mov edi, DWORD PTR [eax+2216]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_xts_decrypt_unit_aesni:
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
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2208], ebx
	mov DWORD PTR [eax+2212], esi
	mov DWORD PTR [eax+2216], edi
	mov esi, eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [ecx]
	mov DWORD PTR [esi+2176], edx
	mov edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi+2180], edx
	mov edx, DWORD PTR [ecx+8]
	mov DWORD PTR [esi+2184], edx
	mov edx, DWORD PTR [ecx+12]
	mov DWORD PTR [esi+2188], edx
	mov eax, 0
	mov DWORD PTR [esi+2192], eax
	mov DWORD PTR [esi+2196], eax
	mov DWORD PTR [esi+2200], eax
	mov DWORD PTR [esi+2204], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov ebx, esi
	add ebx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+24]
	and esi, 15
	je 20f
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	sub edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esi+2176]
	mov DWORD PTR [esi+2192], eax
	mov eax, DWORD PTR [esi+2180]
	mov DWORD PTR [esi+2196], eax
	mov eax, DWORD PTR [esi+2184]
	mov DWORD PTR [esi+2200], eax
	mov eax, DWORD PTR [esi+2188]
	mov DWORD PTR [esi+2204], eax
	mov ebx, esi
	add ebx, 2192
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov edi, DWORD PTR [ebx+12]
	add eax, eax
	adc ecx, ecx
	adc edx, edx
	adc edi, edi
	sbb esi, esi
	and esi, 135
	xor eax, esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], edi
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+24]
	and ecx, 15
	mov edx, DWORD PTR [esp+24]
	sub edx, ecx
	add edx, DWORD PTR [esp+20]
	sub edx, 16
22:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edx+16]
	mov BYTE PTR [edx], bl
	mov BYTE PTR [edx+16], al
	add edx, 1
	sub ecx, 1
	jne 22b
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 21f
20:
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
21:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2208]
	mov esi, DWORD PTR [eax+2212]
	mov edi, DWORD PTR [eax+2216]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_xts_encrypt_unit_ssse3:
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
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2208], ebx
	mov DWORD PTR [eax+2212], esi
	mov DWORD PTR [eax+2216], edi
	mov esi, eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [ecx]
	mov DWORD PTR [esi+2176], edx
	mov edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi+2180], edx
	mov edx, DWORD PTR [ecx+8]
	mov DWORD PTR [esi+2184], edx
	mov edx, DWORD PTR [ecx+12]
	mov DWORD PTR [esi+2188], edx
	mov eax, 0
	mov DWORD PTR [esi+2192], eax
	mov DWORD PTR [esi+2196], eax
	mov DWORD PTR [esi+2200], eax
	mov DWORD PTR [esi+2204], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov ebx, esi
	add ebx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+24]
	and esi, 15
	je 20f
	mov ecx, DWORD PTR [esp+24]
	and ecx, 15
	mov edx, DWORD PTR [esp+24]
	sub edx, ecx
	add edx, DWORD PTR [esp+20]
	sub edx, 16
21:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edx+16]
	mov BYTE PTR [edx], bl
	mov BYTE PTR [edx+16], al
	add edx, 1
	sub ecx, 1
	jne 21b
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2208]
	mov esi, DWORD PTR [eax+2212]
	mov edi, DWORD PTR [eax+2216]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_xts_decrypt_unit_ssse3:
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
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2208], ebx
	mov DWORD PTR [eax+2212], esi
	mov DWORD PTR [eax+2216], edi
	mov esi, eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [ecx]
	mov DWORD PTR [esi+2176], edx
	mov edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi+2180], edx
	mov edx, DWORD PTR [ecx+8]
	mov DWORD PTR [esi+2184], edx
	mov edx, DWORD PTR [ecx+12]
	mov DWORD PTR [esi+2188], edx
	mov eax, 0
	mov DWORD PTR [esi+2192], eax
	mov DWORD PTR [esi+2196], eax
	mov DWORD PTR [esi+2200], eax
	mov DWORD PTR [esi+2204], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov ebx, esi
	add ebx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+24]
	and esi, 15
	je 20f
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	sub edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esi+2176]
	mov DWORD PTR [esi+2192], eax
	mov eax, DWORD PTR [esi+2180]
	mov DWORD PTR [esi+2196], eax
	mov eax, DWORD PTR [esi+2184]
	mov DWORD PTR [esi+2200], eax
	mov eax, DWORD PTR [esi+2188]
	mov DWORD PTR [esi+2204], eax
	mov ebx, esi
	add ebx, 2192
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov edi, DWORD PTR [ebx+12]
	add eax, eax
	adc ecx, ecx
	adc edx, edx
	adc edi, edi
	sbb esi, esi
	and esi, 135
	xor eax, esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], edi
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+24]
	and ecx, 15
	mov edx, DWORD PTR [esp+24]
	sub edx, ecx
	add edx, DWORD PTR [esp+20]
	sub edx, 16
22:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edx+16]
	mov BYTE PTR [edx], bl
	mov BYTE PTR [edx+16], al
	add edx, 1
	sub ecx, 1
	jne 22b
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 21f
20:
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
21:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2208]
	mov esi, DWORD PTR [eax+2212]
	mov edi, DWORD PTR [eax+2216]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_xts_encrypt_unit:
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
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2208], ebx
	mov DWORD PTR [eax+2212], esi
	mov DWORD PTR [eax+2216], edi
	mov esi, eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [ecx]
	mov DWORD PTR [esi+2176], edx
	mov edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi+2180], edx
	mov edx, DWORD PTR [ecx+8]
	mov DWORD PTR [esi+2184], edx
	mov edx, DWORD PTR [ecx+12]
	mov DWORD PTR [esi+2188], edx
	mov eax, 0
	mov DWORD PTR [esi+2192], eax
	mov DWORD PTR [esi+2196], eax
	mov DWORD PTR [esi+2200], eax
	mov DWORD PTR [esi+2204], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov ebx, esi
	add ebx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+24]
	and esi, 15
	je 20f
	mov ecx, DWORD PTR [esp+24]
	and ecx, 15
	mov edx, DWORD PTR [esp+24]
	sub edx, ecx
	add edx, DWORD PTR [esp+20]
	sub edx, 16
21:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edx+16]
	mov BYTE PTR [edx], bl
	mov BYTE PTR [edx+16], al
	add edx, 1
	sub ecx, 1
	jne 21b
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2208]
	mov esi, DWORD PTR [eax+2212]
	mov edi, DWORD PTR [eax+2216]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_xts_decrypt_unit:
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
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2208], ebx
	mov DWORD PTR [eax+2212], esi
	mov DWORD PTR [eax+2216], edi
	mov esi, eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [ecx]
	mov DWORD PTR [esi+2176], edx
	mov edx, DWORD PTR [ecx+4]
	mov DWORD PTR [esi+2180], edx
	mov edx, DWORD PTR [ecx+8]
	mov DWORD PTR [esi+2184], edx
	mov edx, DWORD PTR [ecx+12]
	mov DWORD PTR [esi+2188], edx
	mov eax, 0
	mov DWORD PTR [esi+2192], eax
	mov DWORD PTR [esi+2196], eax
	mov DWORD PTR [esi+2200], eax
	mov DWORD PTR [esi+2204], eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov ebx, esi
	add ebx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_encrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+24]
	and esi, 15
	je 20f
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	sub edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esi+2176]
	mov DWORD PTR [esi+2192], eax
	mov eax, DWORD PTR [esi+2180]
	mov DWORD PTR [esi+2196], eax
	mov eax, DWORD PTR [esi+2184]
	mov DWORD PTR [esi+2200], eax
	mov eax, DWORD PTR [esi+2188]
	mov DWORD PTR [esi+2204], eax
	mov ebx, esi
	add ebx, 2192
	mov eax, DWORD PTR [ebx]
	mov ecx, DWORD PTR [ebx+4]
	mov edx, DWORD PTR [ebx+8]
	mov edi, DWORD PTR [ebx+12]
	add eax, eax
	adc ecx, ecx
	adc edx, edx
	adc edi, edi
	sbb esi, esi
	and esi, 135
	xor eax, esi
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov DWORD PTR [ebx+12], edi
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2192
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+24]
	and ecx, 15
	mov edx, DWORD PTR [esp+24]
	sub edx, ecx
	add edx, DWORD PTR [esp+20]
	sub edx, 16
22:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edx+16]
	mov BYTE PTR [edx], bl
	mov BYTE PTR [edx+16], al
	add edx, 1
	sub ecx, 1
	jne 22b
	mov eax, DWORD PTR [esp+24]
	and eax, 15
	mov ebx, DWORD PTR [esp+24]
	sub ebx, eax
	add ebx, DWORD PTR [esp+20]
	sub ebx, 16
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov edi, 1
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	jmp 21f
20:
	mov esi, DWORD PTR [esp+28]
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	mov edx, esi
	add edx, 2176
	mov ebx, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+24]
	shr edi, 4
	push esi
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_xts_decrypt}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
21:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2208]
	mov esi, DWORD PTR [eax+2212]
	mov edi, DWORD PTR [eax+2216]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
