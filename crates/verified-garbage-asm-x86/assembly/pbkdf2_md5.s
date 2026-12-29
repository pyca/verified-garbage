// The functions of `src/pbkdf2_md5.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_md5:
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
	lea esp, [esp-1060]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1064]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1068]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1072]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1076]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1080]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+1084]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+1088]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+384], ebx
	mov DWORD PTR [eax+388], esi
	mov DWORD PTR [eax+392], edi
	mov ebx, eax
	mov ecx, DWORD PTR [esp+8]
	cmp ecx, 65
	jae 20f
	mov edx, DWORD PTR [esp+4]
	jmp 21f
20:
	mov edi, ebx
	add edi, 640
	push edi
	call {vg_md5_init_core}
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
	call {vg_md5_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, 0
	mov edx, ebx
	add edx, 752
	push ebx
	push edx
	push ecx
	push eax
	push edi
	call {vg_md5_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 752
	mov ecx, 16
21:
	mov edi, ebx
	add edi, 400
	mov esi, ebx
	add esi, 480
	push ebx
	push ecx
	push edx
	push esi
	push edi
	call {vg_hmac_md5_init_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, 0
22:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+400]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+560], dl
	add ecx, 1
	cmp ecx, 80
	jne 22b
	mov edi, ebx
	add edi, 560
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
	call {vg_md5_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1
	bswap eax
	mov DWORD PTR [ebx+768], eax
	mov eax, 0
	mov DWORD PTR [ebx+772], eax
	mov ecx, DWORD PTR [esp+28]
	test ecx, ecx
	je 23f
24:
	mov ecx, 0
25:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+560]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+640], dl
	add ecx, 1
	cmp ecx, 80
	jne 25b
	mov edi, ebx
	add edi, 640
	mov esi, DWORD PTR [esp+16]
	add esi, 64
	mov eax, 0
	mov ecx, 4
	mov edx, ebx
	add edx, 768
	push ebx
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_md5_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebx
	add edx, 640
	mov esi, ebx
	add esi, 480
	mov eax, DWORD PTR [esp+16]
	add eax, 68
	mov ecx, 0
	mov edi, ebx
	add edi, 720
	push ebx
	push edi
	push ecx
	push eax
	push esi
	push edx
	call {vg_hmac_md5_finalize_scratch}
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
	movzx edx, BYTE PTR [eax+720]
	mov eax, ebx
	add eax, ecx
	mov BYTE PTR [eax+736], dl
	add ecx, 1
	cmp ecx, 16
	jne 26b
	mov esi, ebx
	add esi, 400
	mov eax, ebx
	add eax, 720
	mov ecx, DWORD PTR [esp+20]
	sub ecx, 1
	mov edx, ebx
	add edx, 736
	push ebx
	push edx
	push ecx
	push eax
	push esi
	call {vg_pbkdf2_hmac_md5_iterate}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [ebx+772]
	mov ecx, DWORD PTR [esp+28]
	sub ecx, eax
	cmp ecx, 16
	jb 27f
	mov ecx, 16
27:
	mov esi, ecx
	mov edi, DWORD PTR [esp+24]
	add edi, eax
	mov ecx, 0
28:
	mov eax, ebx
	add eax, ecx
	movzx edx, BYTE PTR [eax+736]
	mov eax, edi
	add eax, ecx
	mov BYTE PTR [eax], dl
	add ecx, 1
	cmp ecx, esi
	jne 28b
	mov ecx, DWORD PTR [ebx+772]
	add ecx, esi
	mov DWORD PTR [ebx+772], ecx
	mov eax, DWORD PTR [ebx+768]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+768], eax
	mov eax, DWORD PTR [esp+28]
	cmp ecx, eax
	jne 24b
23:
	mov eax, ebx
	mov ebx, DWORD PTR [eax+384]
	mov esi, DWORD PTR [eax+388]
	mov edi, DWORD PTR [eax+392]
	lea esp, [esp+1060]
	pxor xmm0, xmm0
	lea esp, [esp-1136]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+1088], xmm0
	movdqu XMMWORD PTR [esp+1104], xmm0
	movdqu XMMWORD PTR [esp+1120], xmm0
	mov ecx, esp
	add ecx, 1088
29:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 29b
	mov ecx, 0
	lea esp, [esp+1136]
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
