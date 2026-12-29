// The functions of `src/rsa_pkcs1_sig.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_verify_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-60]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+52], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-2112]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2164]
	cmp eax, DWORD PTR [esp+2136]
	jne 20f
	mov eax, esp
	add eax, 64
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+2136]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2176]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2180]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2140]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2144]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2160]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2136]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2168]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2172]
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov DWORD PTR [esp+40], eax
	mov edi, esp
	add edi, 1088
	mov ecx, DWORD PTR [esp+2136]
	mov edx, DWORD PTR [esp+2148]
	mov esi, DWORD PTR [esp+2152]
	mov eax, DWORD PTR [esp+2156]
	call {vg_rsa_pkcs1_encode}
	cmp eax, 0
	je 22f
	mov esi, esp
	add esi, 64
	mov edi, esp
	add edi, 1088
	mov ecx, DWORD PTR [esp+2136]
	mov ebx, 0
24:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov eax, 0
	sub eax, ebx
	or eax, ebx
	shr eax, 31
	xor eax, 1
	mov ecx, DWORD PTR [esp+40]
	and eax, ecx
	jmp 23f
22:
	mov eax, 0
23:
	jmp 21f
20:
	mov eax, 0
21:
	lea esp, [esp+2112]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2228]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2176], xmm0
	movdqu XMMWORD PTR [esp+2192], xmm0
	movdqu XMMWORD PTR [esp+2208], xmm0
	mov DWORD PTR [esp+2224], ecx
	mov ecx, esp
	add ecx, 2176
25:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 25b
	mov ecx, 0
	lea esp, [esp+2228]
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
	lea esp, [esp+60]
	pop ebp
	ret
	.p2align 6

vg_rsa_pkcs1_recover_precomputed:
	push ebp
	mov ebp, esp
	lea esp, [esp-60]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+76]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+92]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+96]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+100]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+104]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+108]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+112]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+52], eax
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-2112]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2164]
	cmp eax, DWORD PTR [esp+2144]
	jne 20f
	mov eax, esp
	add eax, 64
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+2144]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2176]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2180]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2148]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2152]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2160]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2144]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2168]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2172]
	mov DWORD PTR [esp+36], eax
	call {vg_rsa_public_precomputed_checked}
	mov DWORD PTR [esp+40], eax
	mov edi, esp
	add edi, 1088
	mov ecx, DWORD PTR [esp+2144]
	mov edx, DWORD PTR [esp+2156]
	mov eax, DWORD PTR [esp+2136]
	mov esi, esp
	add esi, 64
	add esi, DWORD PTR [esp+2144]
	sub esi, DWORD PTR [esp+2136]
	call {vg_rsa_pkcs1_encode}
	cmp eax, 0
	je 22f
	mov esi, esp
	add esi, 64
	mov edi, esp
	add edi, 1088
	mov ecx, DWORD PTR [esp+2144]
	mov ebx, 0
24:
	movzx eax, BYTE PTR [esi]
	movzx edx, BYTE PTR [edi]
	xor eax, edx
	or ebx, eax
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 24b
	mov eax, 0
	sub eax, ebx
	or eax, ebx
	shr eax, 31
	xor eax, 1
	mov ecx, DWORD PTR [esp+40]
	and eax, ecx
	mov ebx, eax
	mov edx, 0
	sub edx, eax
	mov edi, DWORD PTR [esp+2132]
	mov ecx, DWORD PTR [esp+2136]
	mov esi, esp
	add esi, 64
	add esi, DWORD PTR [esp+2144]
	sub esi, DWORD PTR [esp+2136]
25:
	movzx eax, BYTE PTR [esi]
	and eax, edx
	mov BYTE PTR [edi], al
	mov eax, 0
	mov BYTE PTR [esi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 25b
	mov eax, ebx
	jmp 23f
22:
	mov esi, DWORD PTR [esp+2132]
	mov ecx, DWORD PTR [esp+2136]
	mov eax, 0
26:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 26b
23:
	jmp 21f
20:
	mov esi, DWORD PTR [esp+2132]
	mov ecx, DWORD PTR [esp+2136]
	mov eax, 0
27:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 27b
21:
	lea esp, [esp+2112]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2228]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2176], xmm0
	movdqu XMMWORD PTR [esp+2192], xmm0
	movdqu XMMWORD PTR [esp+2208], xmm0
	mov DWORD PTR [esp+2224], ecx
	mov ecx, esp
	add ecx, 2176
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+2228]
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
	lea esp, [esp+60]
	pop ebp
	ret
	.p2align 6

vg_rsa_pkcs1_sign_precomputed:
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
	push ebx
	push ebx
	push esi
	push edi
	lea esp, [esp-1120]
	test byte ptr [esp], 0
	mov edi, esp
	add edi, 96
	mov ecx, DWORD PTR [esp+1152]
	mov edx, DWORD PTR [esp+1164]
	mov esi, DWORD PTR [esp+1168]
	mov eax, DWORD PTR [esp+1172]
	call {vg_rsa_pkcs1_encode}
	cmp eax, 0
	je 20f
	mov eax, DWORD PTR [esp+1140]
	mov DWORD PTR [esp], eax
	mov eax, DWORD PTR [esp+1144]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1148]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1152]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1156]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1160]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 96
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+1152]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+1176]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+1180]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+1184]
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+1188]
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+1192]
	mov DWORD PTR [esp+48], eax
	mov eax, DWORD PTR [esp+1196]
	mov DWORD PTR [esp+52], eax
	mov eax, DWORD PTR [esp+1200]
	mov DWORD PTR [esp+56], eax
	mov eax, DWORD PTR [esp+1204]
	mov DWORD PTR [esp+60], eax
	mov eax, DWORD PTR [esp+1208]
	mov DWORD PTR [esp+64], eax
	mov eax, DWORD PTR [esp+1212]
	mov DWORD PTR [esp+68], eax
	mov eax, DWORD PTR [esp+1216]
	mov DWORD PTR [esp+72], eax
	mov eax, DWORD PTR [esp+1220]
	mov DWORD PTR [esp+76], eax
	mov eax, DWORD PTR [esp+1224]
	mov DWORD PTR [esp+80], eax
	mov eax, DWORD PTR [esp+1228]
	mov DWORD PTR [esp+84], eax
	call {vg_rsa_private_checked_precomputed}
	mov ebx, eax
	mov eax, 0
	mov esi, esp
	add esi, 96
	mov ecx, DWORD PTR [esp+1152]
22:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 22b
	mov eax, ebx
	jmp 21f
20:
	mov esi, DWORD PTR [esp+1140]
	mov ecx, DWORD PTR [esp+1144]
	mov eax, 0
23:
	mov BYTE PTR [esi], al
	add esi, 1
	sub ecx, 1
	jne 23b
21:
	lea esp, [esp+1120]
	mov edi, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	pop ebx
	pop ebx
	pop ebx
	pop ebx
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
24:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 24b
	mov ecx, 0
	lea esp, [esp-504]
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
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	mov DWORD PTR [esp+496], ecx
	mov DWORD PTR [esp+500], ecx
	lea esp, [esp+504]
	lea esp, [esp+4080]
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
	lea esp, [esp+108]
	pop ebp
	ret
	.p2align 6
