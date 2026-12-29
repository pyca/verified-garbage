// The functions of `src/aes_cfb8.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_cfb8_encrypt_aesni:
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
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+2064], ebx
	mov DWORD PTR [eax+2068], esi
	mov DWORD PTR [eax+2072], edi
	mov esi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+20]
	test eax, eax
	je 20f
21:
	mov edx, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [esp+12]
	mov eax, 0
	mov DWORD PTR [edx+2048], eax
	mov DWORD PTR [edx+2052], eax
	mov DWORD PTR [edx+2056], eax
	mov DWORD PTR [edx+2060], eax
	mov eax, DWORD PTR [edx+2048]
	mov ecx, DWORD PTR [ebx]
	xor eax, ecx
	mov DWORD PTR [edx+2048], eax
	mov eax, DWORD PTR [edx+2052]
	mov ecx, DWORD PTR [ebx+4]
	xor eax, ecx
	mov DWORD PTR [edx+2052], eax
	mov eax, DWORD PTR [edx+2056]
	mov ecx, DWORD PTR [ebx+8]
	xor eax, ecx
	mov DWORD PTR [edx+2056], eax
	mov eax, DWORD PTR [edx+2060]
	mov ecx, DWORD PTR [ebx+12]
	xor eax, ecx
	mov DWORD PTR [edx+2060], eax
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov ebx, edx
	add ebx, 2048
	mov edi, 1
	push edx
	push edi
	push ebx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+24]
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edx+2048]
	xor eax, ecx
	mov BYTE PTR [esi], al
	mov ebx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [ebx+1]
	mov edx, DWORD PTR [ebx+5]
	mov DWORD PTR [ebx], ecx
	mov DWORD PTR [ebx+4], edx
	mov ecx, DWORD PTR [ebx+9]
	mov edx, DWORD PTR [ebx+12]
	mov DWORD PTR [ebx+8], ecx
	mov DWORD PTR [ebx+11], edx
	mov BYTE PTR [ebx+15], al
	add esi, 1
	mov eax, DWORD PTR [esp+20]
	add eax, DWORD PTR [esp+16]
	cmp esi, eax
	jne 21b
20:
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+2064]
	mov esi, DWORD PTR [eax+2068]
	mov edi, DWORD PTR [eax+2072]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-24]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	lea esp, [esp+24]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_cfb8_decrypt_aesni:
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
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	lea esp, [esp-1084]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1088]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1092]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1096]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1100]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1104]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1108]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+1024], ebx
	mov DWORD PTR [eax+1028], esi
	mov DWORD PTR [eax+1032], edi
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+20]
	test edi, edi
	je 20f
21:
	mov ebx, 64
	cmp edi, 64
	jb 22f
	jmp 23f
22:
	mov ebx, edi
23:
	mov eax, DWORD PTR [esp+12]
	movdqu xmm0, XMMWORD PTR [eax]
	mov eax, esi
	mov edx, DWORD PTR [esp+28]
	mov ecx, ebx
24:
	movdqu XMMWORD PTR [edx], xmm0
	movzx ebx, BYTE PTR [eax]
	movd xmm1, ebx
	psrldq xmm0, 1
	pslldq xmm1, 15
	por xmm0, xmm1
	add eax, 1
	add edx, 16
	sub ecx, 1
	jne 24b
	mov ebx, eax
	sub ebx, esi
	mov eax, DWORD PTR [esp+12]
	movdqu XMMWORD PTR [eax], xmm0
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+24]
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov edi, ebx
25:
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edx]
	xor eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edx, 16
	sub edi, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, DWORD PTR [esp+16]
	sub edi, esi
	test edi, edi
	jne 21b
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+1024]
	mov esi, DWORD PTR [eax+1028]
	mov edi, DWORD PTR [eax+1032]
	lea esp, [esp+1084]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1108]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1088], xmm0
	mov DWORD PTR [esp+1104], ecx
	mov ecx, esp
	add ecx, 1088
26:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 26b
	mov ecx, 0
	lea esp, [esp+1108]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_cfb8_encrypt_ssse3:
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
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+2064], ebx
	mov DWORD PTR [eax+2068], esi
	mov DWORD PTR [eax+2072], edi
	mov esi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+20]
	test eax, eax
	je 20f
21:
	mov edx, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [esp+12]
	mov eax, 0
	mov DWORD PTR [edx+2048], eax
	mov DWORD PTR [edx+2052], eax
	mov DWORD PTR [edx+2056], eax
	mov DWORD PTR [edx+2060], eax
	mov eax, DWORD PTR [edx+2048]
	mov ecx, DWORD PTR [ebx]
	xor eax, ecx
	mov DWORD PTR [edx+2048], eax
	mov eax, DWORD PTR [edx+2052]
	mov ecx, DWORD PTR [ebx+4]
	xor eax, ecx
	mov DWORD PTR [edx+2052], eax
	mov eax, DWORD PTR [edx+2056]
	mov ecx, DWORD PTR [ebx+8]
	xor eax, ecx
	mov DWORD PTR [edx+2056], eax
	mov eax, DWORD PTR [edx+2060]
	mov ecx, DWORD PTR [ebx+12]
	xor eax, ecx
	mov DWORD PTR [edx+2060], eax
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov ebx, edx
	add ebx, 2048
	mov edi, 1
	push edx
	push edi
	push ebx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+24]
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edx+2048]
	xor eax, ecx
	mov BYTE PTR [esi], al
	mov ebx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [ebx+1]
	mov edx, DWORD PTR [ebx+5]
	mov DWORD PTR [ebx], ecx
	mov DWORD PTR [ebx+4], edx
	mov ecx, DWORD PTR [ebx+9]
	mov edx, DWORD PTR [ebx+12]
	mov DWORD PTR [ebx+8], ecx
	mov DWORD PTR [ebx+11], edx
	mov BYTE PTR [ebx+15], al
	add esi, 1
	mov eax, DWORD PTR [esp+20]
	add eax, DWORD PTR [esp+16]
	cmp esi, eax
	jne 21b
20:
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+2064]
	mov esi, DWORD PTR [eax+2068]
	mov edi, DWORD PTR [eax+2072]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-24]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	lea esp, [esp+24]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_cfb8_decrypt_ssse3:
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
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	lea esp, [esp-1084]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1088]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1092]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1096]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1100]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1104]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1108]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+1024], ebx
	mov DWORD PTR [eax+1028], esi
	mov DWORD PTR [eax+1032], edi
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+20]
	test edi, edi
	je 20f
21:
	mov ebx, 64
	cmp edi, 64
	jb 22f
	jmp 23f
22:
	mov ebx, edi
23:
	mov eax, DWORD PTR [esp+12]
	movdqu xmm0, XMMWORD PTR [eax]
	mov eax, esi
	mov edx, DWORD PTR [esp+28]
	mov ecx, ebx
24:
	movdqu XMMWORD PTR [edx], xmm0
	movzx ebx, BYTE PTR [eax]
	movd xmm1, ebx
	psrldq xmm0, 1
	pslldq xmm1, 15
	por xmm0, xmm1
	add eax, 1
	add edx, 16
	sub ecx, 1
	jne 24b
	mov ebx, eax
	sub ebx, esi
	mov eax, DWORD PTR [esp+12]
	movdqu XMMWORD PTR [eax], xmm0
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+24]
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks_ssse3}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov edi, ebx
25:
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edx]
	xor eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edx, 16
	sub edi, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, DWORD PTR [esp+16]
	sub edi, esi
	test edi, edi
	jne 21b
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+1024]
	mov esi, DWORD PTR [eax+1028]
	mov edi, DWORD PTR [eax+1032]
	lea esp, [esp+1084]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1108]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1088], xmm0
	mov DWORD PTR [esp+1104], ecx
	mov ecx, esp
	add ecx, 1088
26:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 26b
	mov ecx, 0
	lea esp, [esp+1108]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_cfb8_encrypt:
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
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+2064], ebx
	mov DWORD PTR [eax+2068], esi
	mov DWORD PTR [eax+2072], edi
	mov esi, DWORD PTR [esp+16]
	mov eax, DWORD PTR [esp+20]
	test eax, eax
	je 20f
21:
	mov edx, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [esp+12]
	mov eax, 0
	mov DWORD PTR [edx+2048], eax
	mov DWORD PTR [edx+2052], eax
	mov DWORD PTR [edx+2056], eax
	mov DWORD PTR [edx+2060], eax
	mov eax, DWORD PTR [edx+2048]
	mov ecx, DWORD PTR [ebx]
	xor eax, ecx
	mov DWORD PTR [edx+2048], eax
	mov eax, DWORD PTR [edx+2052]
	mov ecx, DWORD PTR [ebx+4]
	xor eax, ecx
	mov DWORD PTR [edx+2052], eax
	mov eax, DWORD PTR [edx+2056]
	mov ecx, DWORD PTR [ebx+8]
	xor eax, ecx
	mov DWORD PTR [edx+2056], eax
	mov eax, DWORD PTR [edx+2060]
	mov ecx, DWORD PTR [ebx+12]
	xor eax, ecx
	mov DWORD PTR [edx+2060], eax
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov ebx, edx
	add ebx, 2048
	mov edi, 1
	push edx
	push edi
	push ebx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+24]
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edx+2048]
	xor eax, ecx
	mov BYTE PTR [esi], al
	mov ebx, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [ebx+1]
	mov edx, DWORD PTR [ebx+5]
	mov DWORD PTR [ebx], ecx
	mov DWORD PTR [ebx+4], edx
	mov ecx, DWORD PTR [ebx+9]
	mov edx, DWORD PTR [ebx+12]
	mov DWORD PTR [ebx+8], ecx
	mov DWORD PTR [ebx+11], edx
	mov BYTE PTR [ebx+15], al
	add esi, 1
	mov eax, DWORD PTR [esp+20]
	add eax, DWORD PTR [esp+16]
	cmp esi, eax
	jne 21b
20:
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+2064]
	mov esi, DWORD PTR [eax+2068]
	mov edi, DWORD PTR [eax+2072]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-24]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	lea esp, [esp+24]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_aes_cfb8_decrypt:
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
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+56]
	mov DWORD PTR [esp+24], eax
	lea esp, [esp-1084]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1088]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1092]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1096]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1100]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1104]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1108]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+1024], ebx
	mov DWORD PTR [eax+1028], esi
	mov DWORD PTR [eax+1032], edi
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+20]
	test edi, edi
	je 20f
21:
	mov ebx, 64
	cmp edi, 64
	jb 22f
	jmp 23f
22:
	mov ebx, edi
23:
	mov eax, DWORD PTR [esp+12]
	movdqu xmm0, XMMWORD PTR [eax]
	mov eax, esi
	mov edx, DWORD PTR [esp+28]
	mov ecx, ebx
24:
	movdqu XMMWORD PTR [edx], xmm0
	movzx ebx, BYTE PTR [eax]
	movd xmm1, ebx
	psrldq xmm0, 1
	pslldq xmm1, 15
	por xmm0, xmm1
	add eax, 1
	add edx, 16
	sub ecx, 1
	jne 24b
	mov ebx, eax
	sub ebx, esi
	mov eax, DWORD PTR [esp+12]
	movdqu XMMWORD PTR [eax], xmm0
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+28]
	mov edi, DWORD PTR [esp+24]
	push edi
	push ebx
	push edx
	push ecx
	push eax
	call {vg_aes_encrypt_blocks}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+28]
	mov edi, ebx
25:
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edx]
	xor eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	add edx, 16
	sub edi, 1
	jne 25b
	mov edi, DWORD PTR [esp+20]
	add edi, DWORD PTR [esp+16]
	sub edi, esi
	test edi, edi
	jne 21b
20:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+1024]
	mov esi, DWORD PTR [eax+1028]
	mov edi, DWORD PTR [eax+1032]
	lea esp, [esp+1084]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1108]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1088], xmm0
	mov DWORD PTR [esp+1104], ecx
	mov ecx, esp
	add ecx, 1088
26:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 26b
	mov ecx, 0
	lea esp, [esp+1108]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6
