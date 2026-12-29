// The functions of `src/rsa_pkcs1_enc.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_encrypt_random:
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
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-1088]
	test byte ptr [esp], 0
	mov edx, DWORD PTR [esp+1124]
	mov eax, DWORD PTR [esp+1140]
	sub edx, eax
	sub edx, 3
	mov esi, DWORD PTR [esp+1144]
	mov ecx, DWORD PTR [esp+1148]
	mov edi, esp
	add edi, 64
	cmp ecx, 0
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [esi]
	add esi, 1
	sub ecx, 1
	test eax, eax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [edi], al
	add edi, 1
	sub edx, 1
24:
	cmp edx, 0
	je 25f
	test ecx, ecx
25:
	jne 22b
21:
	cmp edx, 0
	je 26f
	mov esi, DWORD PTR [esp+1108]
	mov ecx, DWORD PTR [esp+1124]
	mov eax, 0
28:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 28b
	mov ecx, DWORD PTR [esp+1124]
	mov eax, DWORD PTR [esp+1140]
	sub ecx, eax
	sub ecx, 3
	sub ecx, edx
	mov esi, esp
	add esi, 64
	mov eax, 0
	test ecx, ecx
	jne 29f
	jmp 210f
29:
211:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 211b
210:
	mov eax, DWORD PTR [esp+1148]
	mov ebx, DWORD PTR [esp+1124]
	mov ecx, DWORD PTR [esp+1140]
	sub ebx, ecx
	add ebx, 125
	mov esi, DWORD PTR [esp+1116]
	cmp eax, ebx
	jae 212f
	add eax, edx
	cmp ebx, eax
	jb 214f
	jmp 215f
214:
	mov eax, ebx
215:
	mov ebx, 0
	mov DWORD PTR [esi], ebx
	mov DWORD PTR [esi+4], ebx
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], ebx
	mov eax, 0
	jmp 213f
212:
	mov DWORD PTR [esi], eax
	mov eax, 0
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, 3
213:
	jmp 27f
26:
	mov eax, DWORD PTR [esp+1116]
	mov ebx, DWORD PTR [esp+1148]
	sub ebx, ecx
	mov DWORD PTR [eax], ebx
	mov ebx, 0
	mov DWORD PTR [eax+4], ebx
	mov DWORD PTR [eax+8], ebx
	mov DWORD PTR [eax+12], ebx
	mov eax, DWORD PTR [esp+1108]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+1124]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1120]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1124]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1128]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1132]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1136]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+1140]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 64
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+1124]
	mov ebx, DWORD PTR [esp+1140]
	sub eax, ebx
	sub eax, 3
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+1152]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+1156]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+1160]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+1164]
	mov DWORD PTR [esp+52], eax
	call {vg_rsa_pkcs1_encrypt_precomputed}
	mov ebx, 2
	sub ebx, eax
	mov esi, esp
	add esi, 64
	mov ecx, DWORD PTR [esp+1124]
	mov eax, DWORD PTR [esp+1140]
	sub ecx, eax
	sub ecx, 3
	mov eax, 0
216:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 216b
	mov eax, ebx
27:
	lea esp, [esp+1088]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2296]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2240], xmm0
	movdqu XMMWORD PTR [esp+2256], xmm0
	movdqu XMMWORD PTR [esp+2272], xmm0
	mov DWORD PTR [esp+2288], ecx
	mov DWORD PTR [esp+2292], ecx
	mov ecx, esp
	add ecx, 2240
217:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 217b
	mov ecx, 0
	lea esp, [esp+2296]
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
	lea esp, [esp+76]
	pop ebp
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed_sha256_shani:
	push ebp
	mov ebp, esp
	lea esp, [esp-108]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+156]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+100], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-144]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+228]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+232]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+236]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+240]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+244]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+248]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+96], eax
	call {vg_rsa_pkcs1_decrypt_precomputed_body_sha256_shani}
	mov DWORD PTR [esp+100], eax
	mov ecx, DWORD PTR [esp+180]
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	add esi, ecx
	mov eax, 0
20:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 20b
	mov esi, DWORD PTR [esp+164]
	mov ebx, DWORD PTR [esp+248]
	add ebx, 2048
	mov ecx, DWORD PTR [esp+180]
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 21b
	mov eax, DWORD PTR [esp+180]
	mov edx, DWORD PTR [esp+172]
	mov edx, DWORD PTR [edx]
	sub eax, edx
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
22:
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+180]
23:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 23b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov ecx, DWORD PTR [esp+180]
	cmp ecx, eax
	jae 22b
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov ebx, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+180]
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov eax, DWORD PTR [esp+100]
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3732]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+3712], xmm0
	mov DWORD PTR [esp+3728], ecx
	mov ecx, esp
	add ecx, 3712
25:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 25b
	mov ecx, 0
	lea esp, [esp+3732]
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
	lea esp, [esp+108]
	pop ebp
	ret
	.p2align 6

vg_rsa_pkcs1_decrypt_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-108]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+132]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+136]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+140]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+144]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+148]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+152]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+156]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+160]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+96], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+100], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-144]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+164]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+168]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+172]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+176]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+180]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+184]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+188]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+192]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+196]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+200]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+204]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+208]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+212]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+216]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+220]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+224]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+228]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+232]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+236]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+240]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+244]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+248]
	mov DWORD PTR [esp+84], eax
	mov eax, DWORD PTR [esp+252]
	mov DWORD PTR [esp+88], eax
	mov eax, DWORD PTR [esp+256]
	mov DWORD PTR [esp+92], eax
	mov eax, DWORD PTR [esp+260]
	mov DWORD PTR [esp+96], eax
	call {vg_rsa_pkcs1_decrypt_precomputed_body}
	mov DWORD PTR [esp+100], eax
	mov ecx, DWORD PTR [esp+180]
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	add esi, ecx
	mov eax, 0
20:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 20b
	mov esi, DWORD PTR [esp+164]
	mov ebx, DWORD PTR [esp+248]
	add ebx, 2048
	mov ecx, DWORD PTR [esp+180]
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 21b
	mov eax, DWORD PTR [esp+180]
	mov edx, DWORD PTR [esp+172]
	mov edx, DWORD PTR [edx]
	sub eax, edx
	mov DWORD PTR [esp+120], eax
	mov eax, 1
	mov DWORD PTR [esp+124], eax
22:
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov edi, esi
	add edi, DWORD PTR [esp+124]
	mov eax, DWORD PTR [esp+120]
	and eax, 1
	mov edx, 0
	sub edx, eax
	mov ecx, DWORD PTR [esp+180]
23:
	movzx eax, BYTE PTR [esi]
	movzx ebx, BYTE PTR [edi]
	xor ebx, eax
	and ebx, edx
	xor eax, ebx
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 23b
	mov eax, DWORD PTR [esp+120]
	shr eax, 1
	mov DWORD PTR [esp+120], eax
	mov eax, DWORD PTR [esp+124]
	add eax, eax
	mov DWORD PTR [esp+124], eax
	mov ecx, DWORD PTR [esp+180]
	cmp ecx, eax
	jae 22b
	mov esi, DWORD PTR [esp+248]
	add esi, 2048
	mov ebx, DWORD PTR [esp+164]
	mov ecx, DWORD PTR [esp+180]
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov eax, DWORD PTR [esp+100]
	lea esp, [esp+144]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3732]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+3712], xmm0
	mov DWORD PTR [esp+3728], ecx
	mov ecx, esp
	add ecx, 3712
25:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 25b
	mov ecx, 0
	lea esp, [esp+3732]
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
	lea esp, [esp+108]
	pop ebp
	ret
	.p2align 6
