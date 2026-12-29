// The functions of `src/pbkdf2_sha256.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha256_shani:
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
	lea esp, [esp-1636]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1640]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1644]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1648]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1652]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1656]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1660]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+1664]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+832], ebx
	mov DWORD PTR [eax+836], esi
	mov DWORD PTR [eax+840], edi
	mov ebx, eax
	mov ecx, DWORD PTR [esp+8]
	cmp ecx, 65
	jae 20f
	mov edx, DWORD PTR [esp+4]
	jmp 21f
20:
	mov edi, ebx
	add edi, 1136
	push edi
	call {vg_sha256_init_core}
	pop eax
	mov eax, 0
	mov esi, 0
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+4]
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, 0
	mov edx, ebx
	add edx, 1296
	push ebx
	push edx
	push ecx
	push eax
	push edi
	call {vg_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 1296
	mov ecx, 32
21:
	mov edi, ebx
	add edi, 848
	mov esi, ebx
	add esi, 944
	push ebx
	push ecx
	push edx
	push esi
	push edi
	call {vg_hmac_sha256_init_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
22:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+848]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1040], dl
	add ecx, 1
	cmp ecx, 96
	jne 22b
	mov edi, ebx
	add edi, 1040
	mov eax, 0
	mov esi, 64
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+12]
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+1328], eax
	mov eax, 0
	mov DWORD PTR [ebx+1332], eax
	mov ecx, DWORD PTR [esp+28]
	test ecx, ecx
	je 23f
24:
	mov ecx, 0
25:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1040]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1136], dl
	add ecx, 1
	cmp ecx, 96
	jne 25b
	mov edi, ebx
	add edi, 1136
	mov esi, DWORD PTR [esp+16]
	add esi, 64
	mov eax, 0
	mov ecx, 4
	mov edx, ebx
	add edx, 1328
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 1136
	mov esi, ebx
	add esi, 944
	mov eax, DWORD PTR [esp+16]
	add eax, 68
	mov ecx, 0
	mov edi, ebx
	add edi, 1232
	push ebx
	push edi
	push ecx
	push eax
	push esi
	push edx
	call {vg_hmac_sha256_finalize_scratch_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
26:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1232]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1264], dl
	add ecx, 1
	cmp ecx, 32
	jne 26b
	mov esi, ebx
	add esi, 848
	mov eax, ebx
	add eax, 1232
	mov ecx, DWORD PTR [esp+20]
	sub ecx, 1
	mov edx, ebx
	add edx, 1264
	push ebx
	push edx
	push ecx
	push eax
	push esi
	call {vg_pbkdf2_hmac_sha256_iterate_shani}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+1332]
	mov ecx, DWORD PTR [esp+28]
	sub ecx, eax
	cmp ecx, 32
	jb 27f
	mov ecx, 32
27:
	mov esi, ecx
	mov edi, DWORD PTR [esp+24]
	add edi, eax
	mov ecx, 0
28:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1264]
	mov eax, edi
	add eax, ecx
	mov BYTE PTR [eax], dl
	add ecx, 1
	cmp ecx, esi
	jne 28b
	mov ecx, DWORD PTR [ebx+1332]
	add ecx, esi
	mov DWORD PTR [ebx+1332], ecx
	mov eax, DWORD PTR [ebx+1328]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+1328], eax
	mov eax, DWORD PTR [esp+28]
	cmp ecx, eax
	jne 24b
23:
	mov eax, ebx
	mov ebx, DWORD PTR [eax+832]
	mov esi, DWORD PTR [eax+836]
	mov edi, DWORD PTR [eax+840]
	lea esp, [esp+1636]
	pxor xmm0, xmm0
	lea esp, [esp-1712]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1664], xmm0
	movdqu XMMWORD PTR [esp+1680], xmm0
	movdqu XMMWORD PTR [esp+1696], xmm0
	mov ecx, esp
	add ecx, 1664
29:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 29b
	mov ecx, 0
	lea esp, [esp+1712]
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

vg_pbkdf2_hmac_sha256:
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
	lea esp, [esp-1636]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1640]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1644]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1648]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1652]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1656]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1660]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+1664]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+832], ebx
	mov DWORD PTR [eax+836], esi
	mov DWORD PTR [eax+840], edi
	mov ebx, eax
	mov ecx, DWORD PTR [esp+8]
	cmp ecx, 65
	jae 20f
	mov edx, DWORD PTR [esp+4]
	jmp 21f
20:
	mov edi, ebx
	add edi, 1136
	push edi
	call {vg_sha256_init_core}
	pop eax
	mov eax, 0
	mov esi, 0
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+4]
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, 0
	mov edx, ebx
	add edx, 1296
	push ebx
	push edx
	push ecx
	push eax
	push edi
	call {vg_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 1296
	mov ecx, 32
21:
	mov edi, ebx
	add edi, 848
	mov esi, ebx
	add esi, 944
	push ebx
	push ecx
	push edx
	push esi
	push edi
	call {vg_hmac_sha256_init_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
22:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+848]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1040], dl
	add ecx, 1
	cmp ecx, 96
	jne 22b
	mov edi, ebx
	add edi, 1040
	mov eax, 0
	mov esi, 64
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+12]
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+1328], eax
	mov eax, 0
	mov DWORD PTR [ebx+1332], eax
	mov ecx, DWORD PTR [esp+28]
	test ecx, ecx
	je 23f
24:
	mov ecx, 0
25:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1040]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1136], dl
	add ecx, 1
	cmp ecx, 96
	jne 25b
	mov edi, ebx
	add edi, 1136
	mov esi, DWORD PTR [esp+16]
	add esi, 64
	mov eax, 0
	mov ecx, 4
	mov edx, ebx
	add edx, 1328
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha256_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 1136
	mov esi, ebx
	add esi, 944
	mov eax, DWORD PTR [esp+16]
	add eax, 68
	mov ecx, 0
	mov edi, ebx
	add edi, 1232
	push ebx
	push edi
	push ecx
	push eax
	push esi
	push edx
	call {vg_hmac_sha256_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
26:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1232]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+1264], dl
	add ecx, 1
	cmp ecx, 32
	jne 26b
	mov esi, ebx
	add esi, 848
	mov eax, ebx
	add eax, 1232
	mov ecx, DWORD PTR [esp+20]
	sub ecx, 1
	mov edx, ebx
	add edx, 1264
	push ebx
	push edx
	push ecx
	push eax
	push esi
	call {vg_pbkdf2_hmac_sha256_iterate}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+1332]
	mov ecx, DWORD PTR [esp+28]
	sub ecx, eax
	cmp ecx, 32
	jb 27f
	mov ecx, 32
27:
	mov esi, ecx
	mov edi, DWORD PTR [esp+24]
	add edi, eax
	mov ecx, 0
28:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+1264]
	mov eax, edi
	add eax, ecx
	mov BYTE PTR [eax], dl
	add ecx, 1
	cmp ecx, esi
	jne 28b
	mov ecx, DWORD PTR [ebx+1332]
	add ecx, esi
	mov DWORD PTR [ebx+1332], ecx
	mov eax, DWORD PTR [ebx+1328]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+1328], eax
	mov eax, DWORD PTR [esp+28]
	cmp ecx, eax
	jne 24b
23:
	mov eax, ebx
	mov ebx, DWORD PTR [eax+832]
	mov esi, DWORD PTR [eax+836]
	mov edi, DWORD PTR [eax+840]
	lea esp, [esp+1636]
	pxor xmm0, xmm0
	lea esp, [esp-1712]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1664], xmm0
	movdqu XMMWORD PTR [esp+1680], xmm0
	movdqu XMMWORD PTR [esp+1696], xmm0
	mov ecx, esp
	add ecx, 1664
29:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 29b
	mov ecx, 0
	lea esp, [esp+1712]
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
