// The functions of `src/rsa_oaep.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_encrypt_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-76]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+72], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-144]
	test byte ptr [esp], 0
	mov ecx, DWORD PTR [esp+228]
	mov ecx, DWORD PTR [ecx+24]
	mov eax, DWORD PTR [esp+176]
	add ecx, ecx
	add ecx, 2
	sub eax, ecx
	sbb ebx, ebx
	cmp eax, DWORD PTR [esp+200]
	sbb edx, edx
	or ebx, edx
	test ebx, ebx
	jne 20f
	mov esi, DWORD PTR [esp+212]
	add esi, 1024
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
22:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 22b
	mov ecx, DWORD PTR [esp+228]
	mov ecx, DWORD PTR [ecx+24]
	mov esi, DWORD PTR [esp+204]
	mov ebx, DWORD PTR [esp+212]
	add ebx, 1025
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 23b
	mov edx, DWORD PTR [esp+228]
	mov DWORD PTR [esp+132], edx
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+188]
	mov ecx, DWORD PTR [esp+192]
	mov esi, DWORD PTR [esp+212]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov eax, DWORD PTR [esp+192]
	mov ecx, 0
	mov edx, DWORD PTR [esp+212]
	add edx, 832
	mov esi, DWORD PTR [esp+212]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+228]
	mov ecx, DWORD PTR [ecx+24]
	mov esi, DWORD PTR [esp+212]
	add esi, 832
	mov ebx, DWORD PTR [esp+212]
	add ebx, 1025
	add ebx, ecx
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov ebx, DWORD PTR [esp+212]
	add ebx, 1024
	add ebx, DWORD PTR [esp+176]
	sub ebx, DWORD PTR [esp+200]
	sub ebx, 1
	mov eax, 1
	mov BYTE PTR [ebx], al
	add ebx, 1
	mov esi, DWORD PTR [esp+196]
	mov ecx, DWORD PTR [esp+200]
	test ecx, ecx
	je 25f
26:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 26b
25:
	mov edx, DWORD PTR [esp+228]
	mov edx, DWORD PTR [edx+24]
	mov eax, DWORD PTR [esp+212]
	add eax, 1025
	add eax, edx
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+176]
	sub eax, edx
	sub eax, 1
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+212]
	add eax, 1025
	mov DWORD PTR [esp+80], eax
	mov eax, edx
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+232]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
27:
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+212]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+212]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+212]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+212]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+212]
	add edx, 832
	mov esi, DWORD PTR [esp+212]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+212]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
28:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 28b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 27b
	mov edx, DWORD PTR [esp+228]
	mov edx, DWORD PTR [edx+24]
	mov eax, DWORD PTR [esp+212]
	add eax, 1025
	mov DWORD PTR [esp+88], eax
	mov eax, edx
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+212]
	add eax, 1025
	add eax, edx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+176]
	sub eax, edx
	sub eax, 1
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+232]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
29:
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+212]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+212]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+212]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+212]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+212]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+212]
	add edx, 832
	mov esi, DWORD PTR [esp+212]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+212]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
210:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 29b
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+212]
	add eax, 1024
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+212]
	add eax, 8192
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+216]
	sub eax, 1024
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	jmp 21f
20:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+176]
	mov eax, 0
211:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 211b
	mov eax, 0
21:
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-260]
	test byte ptr [esp], 0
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
	mov DWORD PTR [esp+256], ecx
	lea esp, [esp+260]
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
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	mov DWORD PTR [esp+60], ecx
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	mov DWORD PTR [esp+72], ecx
	lea esp, [esp+76]
	pop ebp
	ret
	.p2align 6

vg_rsa_oaep_decrypt_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-124]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+156]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+228]
	mov DWORD PTR [esp+100], eax
	mov eax, DWORD PTR [esp+232]
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+236]
	mov DWORD PTR [esp+108], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-144]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+248]
	add eax, 1024
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+240]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+248]
	add eax, 8192
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+252]
	sub eax, 1024
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+264]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+268]
	mov DWORD PTR [esp+84], eax
	call {vg_rsa_private_checked_precomputed}
	mov edx, DWORD PTR [esp+256]
	mov edx, DWORD PTR [edx+24]
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+180]
	add edx, edx
	add edx, 2
	cmp eax, edx
	jb 20f
	mov edx, DWORD PTR [esp+256]
	mov DWORD PTR [esp+132], edx
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+232]
	mov ecx, DWORD PTR [esp+236]
	mov esi, DWORD PTR [esp+248]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov eax, DWORD PTR [esp+236]
	mov ecx, 0
	mov edx, DWORD PTR [esp+248]
	add edx, 896
	mov esi, DWORD PTR [esp+248]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [esp+256]
	mov edx, DWORD PTR [edx+24]
	mov eax, DWORD PTR [esp+248]
	add eax, 1025
	mov DWORD PTR [esp+88], eax
	mov eax, edx
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+248]
	add eax, 1025
	add eax, edx
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+180]
	sub eax, edx
	sub eax, 1
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
22:
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+248]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+248]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+248]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+248]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+248]
	add edx, 832
	mov esi, DWORD PTR [esp+248]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+248]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
23:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 23b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 22b
	mov edx, DWORD PTR [esp+256]
	mov edx, DWORD PTR [edx+24]
	mov eax, DWORD PTR [esp+248]
	add eax, 1025
	add eax, edx
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+180]
	sub eax, edx
	sub eax, 1
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+248]
	add eax, 1025
	mov DWORD PTR [esp+80], eax
	mov eax, edx
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+132], eax
	mov eax, DWORD PTR [eax+24]
	mov DWORD PTR [esp+136], eax
	mov eax, 0
	mov DWORD PTR [esp+104], eax
	mov DWORD PTR [esp+108], eax
24:
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	push ebx
	mov eax, DWORD PTR [esp+136]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov edi, 0
	mov eax, 0
	mov edx, DWORD PTR [esp+80]
	mov ecx, DWORD PTR [esp+84]
	mov esi, DWORD PTR [esp+248]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+104]
	bswap eax
	mov edx, DWORD PTR [esp+248]
	mov DWORD PTR [edx+768], eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov edi, DWORD PTR [esp+84]
	mov eax, 0
	mov edx, DWORD PTR [esp+248]
	add edx, 768
	mov ecx, 4
	mov esi, DWORD PTR [esp+248]
	push esi
	push ecx
	push edx
	push eax
	push edi
	push ebx
	mov eax, DWORD PTR [esp+156]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+248]
	add ebx, 512
	mov eax, DWORD PTR [esp+84]
	add eax, 4
	mov ecx, 0
	mov edx, DWORD PTR [esp+248]
	add edx, 832
	mov esi, DWORD PTR [esp+248]
	push esi
	push edx
	push ecx
	push eax
	push ebx
	mov eax, DWORD PTR [esp+152]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+88]
	add edi, DWORD PTR [esp+108]
	mov esi, DWORD PTR [esp+248]
	add esi, 832
	mov ecx, DWORD PTR [esp+92]
	sub ecx, DWORD PTR [esp+108]
	mov eax, ecx
	sub eax, DWORD PTR [esp+136]
	sbb edx, edx
	and eax, edx
	add eax, DWORD PTR [esp+136]
	mov ecx, eax
25:
	movzx eax, BYTE PTR [edi]
	movzx edx, BYTE PTR [esi]
	xor eax, edx
	mov BYTE PTR [edi], al
	add edi, 1
	add esi, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [esp+104]
	add eax, 1
	mov DWORD PTR [esp+104], eax
	mov eax, DWORD PTR [esp+108]
	add eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+108], eax
	cmp eax, DWORD PTR [esp+92]
	jb 24b
	mov ecx, DWORD PTR [esp+256]
	mov ecx, DWORD PTR [ecx+24]
	mov esi, DWORD PTR [esp+248]
	add esi, 1025
	add esi, ecx
	mov edi, DWORD PTR [esp+248]
	add edi, 896
	mov edx, 0
26:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	or edx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 26b
	mov esi, DWORD PTR [esp+248]
	movzx eax, BYTE PTR [esi+1024]
	or edx, eax
	mov DWORD PTR [esp+112], edx
	mov edx, DWORD PTR [esp+256]
	mov edx, DWORD PTR [edx+24]
	mov esi, DWORD PTR [esp+248]
	add esi, 1025
	add esi, edx
	add esi, edx
	mov ecx, DWORD PTR [esp+180]
	add edx, edx
	add edx, 1
	sub ecx, edx
	mov edi, 0
	mov eax, 0
	mov DWORD PTR [esp+116], eax
	mov DWORD PTR [esp+140], eax
	mov ebx, 0
	sub ebx, 1
27:
	movzx eax, BYTE PTR [esi]
	mov edx, eax
	sub edx, 1
	sbb edx, edx
	xor edx, -1
	and edx, ebx
	and eax, edx
	or eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+140], eax
	mov eax, edi
	and eax, edx
	or eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+116], eax
	xor edx, -1
	and ebx, edx
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esp+112]
	mov edx, DWORD PTR [esp+140]
	xor edx, 1
	or eax, edx
	shr ebx, 31
	or eax, ebx
	mov DWORD PTR [esp+112], eax
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov ecx, 2048
	mov eax, 0
28:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 28b
	mov edx, DWORD PTR [esp+256]
	mov edx, DWORD PTR [edx+24]
	mov esi, DWORD PTR [esp+248]
	add esi, 1025
	add esi, edx
	add esi, edx
	mov ebx, DWORD PTR [esp+248]
	add ebx, 2048
	mov ecx, DWORD PTR [esp+180]
	add edx, edx
	add edx, 1
	sub ecx, edx
29:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 29b
	mov eax, DWORD PTR [esp+116]
	add eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
	mov eax, 10
	mov DWORD PTR [esp+128], eax
210:
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, 1024
211:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov eax, DWORD PTR [esp+128]
	sub eax, 1
	mov DWORD PTR [esp+128], eax
	jne 210b
	mov eax, DWORD PTR [esp+96]
	xor eax, 1
	or eax, DWORD PTR [esp+112]
	cmp eax, 1
	sbb eax, eax
	mov DWORD PTR [esp+100], eax
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov edi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+180]
	mov edx, DWORD PTR [esp+100]
212:
	movzx eax, BYTE PTR [esi]
	and eax, edx
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 212b
	mov edx, DWORD PTR [esp+256]
	mov edx, DWORD PTR [edx+24]
	mov eax, DWORD PTR [esp+180]
	add edx, edx
	add edx, 2
	sub eax, edx
	sub eax, DWORD PTR [esp+116]
	and eax, DWORD PTR [esp+100]
	mov esi, DWORD PTR [esp+172]
	mov DWORD PTR [esi], eax
	mov eax, 0
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esp+96]
	xor eax, 2
	cmp eax, 1
	sbb eax, eax
	and eax, 2
	mov edx, DWORD PTR [esp+100]
	and edx, 1
	or eax, edx
	jmp 21f
20:
	mov esi, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+180]
	mov eax, 0
213:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 213b
	mov esi, DWORD PTR [esp+172]
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esp+96]
	xor eax, 2
	cmp eax, 1
	sbb eax, eax
	and eax, 2
21:
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3608]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+3584], xmm0
	mov DWORD PTR [esp+3600], ecx
	mov DWORD PTR [esp+3604], ecx
	mov ecx, esp
	add ecx, 3584
214:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 214b
	mov ecx, 0
	lea esp, [esp+3608]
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
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	mov DWORD PTR [esp+44], ecx
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	mov DWORD PTR [esp+56], ecx
	mov DWORD PTR [esp+60], ecx
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	mov DWORD PTR [esp+72], ecx
	mov DWORD PTR [esp+76], ecx
	mov DWORD PTR [esp+80], ecx
	mov DWORD PTR [esp+84], ecx
	mov DWORD PTR [esp+88], ecx
	mov DWORD PTR [esp+92], ecx
	mov DWORD PTR [esp+96], ecx
	mov DWORD PTR [esp+100], ecx
	mov DWORD PTR [esp+104], ecx
	mov DWORD PTR [esp+108], ecx
	lea esp, [esp+124]
	pop ebp
	ret
	.p2align 6
