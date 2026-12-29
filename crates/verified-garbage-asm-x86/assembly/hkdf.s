// The functions of `src/hkdf.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hkdf_key:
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
	lea esp, [esp-3424]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], ebx
	mov DWORD PTR [esp+4], esi
	mov DWORD PTR [esp+8], edi
	mov eax, DWORD PTR [esp+3440]
	mov edi, DWORD PTR [esp+3436]
	mov esi, edi
	add esi, 192
	mov edx, DWORD PTR [esp+3428]
	mov ecx, DWORD PTR [esp+3432]
	mov ebx, esp
	add ebx, 16
	push ebx
	push ecx
	push edx
	push esi
	push edi
	mov eax, DWORD PTR [esp+3460]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov edi, DWORD PTR [esp+8]
	lea esp, [esp+3424]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3524]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+3520], ecx
	mov ecx, esp
	add ecx, 3520
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+3524]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_hkdf_extract:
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
	lea esp, [esp-3812]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], ebx
	mov DWORD PTR [esp+4], esi
	mov DWORD PTR [esp+8], edi
	mov eax, DWORD PTR [esp+3840]
	mov ecx, DWORD PTR [eax+20]
	mov DWORD PTR [esp+16], ecx
	mov edi, esp
	add edi, 20
	mov esi, esp
	add esi, 212
	mov edx, DWORD PTR [esp+3816]
	mov ecx, DWORD PTR [esp+3820]
	mov ebx, esp
	add ebx, 404
	push ebx
	push ecx
	push edx
	push esi
	push edi
	mov eax, DWORD PTR [esp+3860]
	mov eax, DWORD PTR [eax]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, esp
	add edi, 20
	mov esi, DWORD PTR [esp+16]
	mov eax, 0
	mov edx, DWORD PTR [esp+3824]
	mov ecx, DWORD PTR [esp+3828]
	mov ebx, esp
	add ebx, 404
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	mov eax, DWORD PTR [esp+3864]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, esp
	add edx, 20
	mov esi, esp
	add esi, 212
	mov eax, DWORD PTR [esp+16]
	add eax, DWORD PTR [esp+3828]
	mov ecx, 0
	mov edi, DWORD PTR [esp+3832]
	mov ebx, esp
	add ebx, 404
	push ebx
	push edi
	push ecx
	push eax
	push esi
	push edx
	mov eax, DWORD PTR [esp+3864]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov edi, DWORD PTR [esp+8]
	lea esp, [esp+3812]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3912]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+3904], ecx
	mov DWORD PTR [esp+3908], ecx
	mov ecx, esp
	add ecx, 3904
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+3912]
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

vg_hkdf_expand:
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
	lea esp, [esp-2172]
	test byte ptr [esp], 0
	mov DWORD PTR [esp], ebx
	mov DWORD PTR [esp+4], esi
	mov DWORD PTR [esp+8], edi
	mov eax, DWORD PTR [esp+2196]
	mov ecx, DWORD PTR [eax+16]
	mov DWORD PTR [esp+16], ecx
	mov ecx, DWORD PTR [eax+20]
	mov DWORD PTR [esp+20], ecx
	mov ecx, 1
	mov DWORD PTR [esp+24], ecx
	mov ecx, DWORD PTR [esp+2188]
	mov DWORD PTR [esp+32], ecx
	mov ecx, 0
	mov DWORD PTR [esp+36], ecx
	mov ecx, DWORD PTR [esp+2192]
	mov DWORD PTR [esp+28], ecx
	test ecx, ecx
	jne 20f
	jmp 21f
20:
22:
	mov esi, DWORD PTR [esp+2176]
	mov ebx, esp
	add ebx, 40
	mov ecx, 192
23:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 23b
	mov edi, esp
	add edi, 40
	mov esi, DWORD PTR [esp+20]
	mov eax, 0
	mov edx, esp
	add edx, 232
	mov ecx, DWORD PTR [esp+36]
	mov ebx, esp
	add ebx, 300
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	mov eax, DWORD PTR [esp+2220]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, esp
	add edi, 40
	mov esi, DWORD PTR [esp+20]
	add esi, DWORD PTR [esp+36]
	mov eax, 0
	mov edx, DWORD PTR [esp+2180]
	mov ecx, DWORD PTR [esp+2184]
	mov ebx, esp
	add ebx, 300
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	mov eax, DWORD PTR [esp+2220]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+24]
	mov BYTE PTR [esp+296], al
	mov edi, esp
	add edi, 40
	mov esi, DWORD PTR [esp+20]
	add esi, DWORD PTR [esp+36]
	add esi, DWORD PTR [esp+2184]
	mov eax, 0
	mov edx, esp
	add edx, 296
	mov ecx, 1
	mov ebx, esp
	add ebx, 300
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	mov eax, DWORD PTR [esp+2220]
	mov eax, DWORD PTR [eax+4]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, esp
	add edx, 40
	mov esi, DWORD PTR [esp+2176]
	add esi, 192
	mov eax, DWORD PTR [esp+20]
	add eax, DWORD PTR [esp+36]
	add eax, DWORD PTR [esp+2184]
	add eax, 1
	mov ecx, 0
	mov edi, esp
	add edi, 232
	mov ebx, esp
	add ebx, 300
	push ebx
	push edi
	push ecx
	push eax
	push esi
	push edx
	mov eax, DWORD PTR [esp+2220]
	mov eax, DWORD PTR [eax+8]
	call eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+28]
	cmp edx, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, edx
25:
	mov edi, ecx
	mov ebx, DWORD PTR [esp+32]
	mov esi, esp
	add esi, 232
26:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [ebx], al
	add ebx, 1
	add esi, 1
	sub ecx, 1
	cmp ecx, 0
	jne 26b
	mov DWORD PTR [esp+32], ebx
	mov edx, DWORD PTR [esp+28]
	sub edx, edi
	mov DWORD PTR [esp+28], edx
	mov ecx, DWORD PTR [esp+16]
	mov DWORD PTR [esp+36], ecx
	mov eax, DWORD PTR [esp+24]
	add eax, 1
	mov DWORD PTR [esp+24], eax
	test edx, edx
	jne 22b
21:
	mov ebx, DWORD PTR [esp]
	mov esi, DWORD PTR [esp+4]
	mov edi, DWORD PTR [esp+8]
	lea esp, [esp+2172]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2248]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2240], ecx
	mov DWORD PTR [esp+2244], ecx
	mov ecx, esp
	add ecx, 2240
27:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 27b
	mov ecx, 0
	lea esp, [esp+2248]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6
