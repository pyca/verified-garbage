// The functions of `src/cmac_aes.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_aes_init_aesni:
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
	lea esp, [esp-2324]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2328]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2332]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2336]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+4]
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
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	shr ecx, 2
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
	mov edx, DWORD PTR [esp+4]
	mov eax, 0
	mov DWORD PTR [edx+272], eax
	mov DWORD PTR [edx+276], eax
	mov DWORD PTR [edx+280], eax
	mov DWORD PTR [edx+284], eax
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2324]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2376]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2368], ecx
	mov DWORD PTR [esp+2372], ecx
	mov ecx, esp
	add ecx, 2368
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2376]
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

vg_cmac_aes_absorb_aesni:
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
	lea esp, [esp-2336]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2340]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2344]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2348]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2352]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2356]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2360]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 20f
	sub eax, 1
	and eax, 15
	add eax, 1
20:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 21f
	jmp 22f
21:
	mov ecx, edx
22:
	mov ebx, ecx
	mov esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+4]
	add edi, 288
	add edi, eax
	test ecx, ecx
	je 23f
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 24b
23:
	mov esi, 0
	mov edx, DWORD PTR [esp+24]
	sub edx, ebx
	je 25f
	mov esi, 1
25:
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, eax
	add edx, 272
	mov ebx, eax
	add ebx, 288
	mov edi, DWORD PTR [esp+28]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 26f
	sub eax, 1
	and eax, 15
	add eax, 1
26:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, edx
28:
	mov edi, ecx
	mov ecx, 0
	mov ebx, DWORD PTR [esp+4]
	add ebx, 288
	mov edx, DWORD PTR [esp+24]
	sub edx, edi
	je 29f
	mov ecx, edx
	sub ecx, 1
	mov eax, ecx
	and eax, 15
	sub ecx, eax
	mov ebx, DWORD PTR [esp+20]
	add ebx, edi
29:
	mov esi, ecx
	shr esi, 4
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, eax
	add edx, 272
	mov edi, DWORD PTR [esp+28]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 210f
	sub eax, 1
	and eax, 15
	add eax, 1
210:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 211f
	jmp 212f
211:
	mov ecx, edx
212:
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ecx
	mov ecx, DWORD PTR [esp+24]
	sub ecx, esi
	add esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+4]
	add edi, 288
	test ecx, ecx
	je 213f
214:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 214b
213:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2336]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2396]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2368], xmm0
	mov DWORD PTR [esp+2384], ecx
	mov DWORD PTR [esp+2388], ecx
	mov DWORD PTR [esp+2392], ecx
	mov ecx, esp
	add ecx, 2368
215:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 215b
	mov ecx, 0
	lea esp, [esp+2396]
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

vg_cmac_aes_finish_aesni:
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
	lea esp, [esp-2332]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2336]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2340]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2344]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2348]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2352]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov esi, DWORD PTR [esp+4]
	add esi, 272
	mov edi, DWORD PTR [esp+20]
	mov ecx, 16
	test ecx, ecx
	je 20f
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 21b
20:
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, esi
	je 22f
	sub esi, 1
	and esi, 15
	add esi, 1
22:
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+20]
	mov ebx, eax
	add ebx, 288
	mov edi, DWORD PTR [esp+24]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2332]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2392]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2368], xmm0
	mov DWORD PTR [esp+2384], ecx
	mov DWORD PTR [esp+2388], ecx
	mov ecx, esp
	add ecx, 2368
23:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 23b
	mov ecx, 0
	lea esp, [esp+2392]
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

vg_cmac_aes_init_ssse3:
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
	lea esp, [esp-2324]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2328]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2332]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2336]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+4]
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
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	shr ecx, 2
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
	mov edx, DWORD PTR [esp+4]
	mov eax, 0
	mov DWORD PTR [edx+272], eax
	mov DWORD PTR [edx+276], eax
	mov DWORD PTR [edx+280], eax
	mov DWORD PTR [edx+284], eax
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2324]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2376]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2368], ecx
	mov DWORD PTR [esp+2372], ecx
	mov ecx, esp
	add ecx, 2368
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2376]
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

vg_cmac_aes_absorb_ssse3:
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
	lea esp, [esp-2336]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2340]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2344]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2348]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2352]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2356]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2360]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 20f
	sub eax, 1
	and eax, 15
	add eax, 1
20:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 21f
	jmp 22f
21:
	mov ecx, edx
22:
	mov ebx, ecx
	mov esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+4]
	add edi, 288
	add edi, eax
	test ecx, ecx
	je 23f
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 24b
23:
	mov esi, 0
	mov edx, DWORD PTR [esp+24]
	sub edx, ebx
	je 25f
	mov esi, 1
25:
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, eax
	add edx, 272
	mov ebx, eax
	add ebx, 288
	mov edi, DWORD PTR [esp+28]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 26f
	sub eax, 1
	and eax, 15
	add eax, 1
26:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, edx
28:
	mov edi, ecx
	mov ecx, 0
	mov ebx, DWORD PTR [esp+4]
	add ebx, 288
	mov edx, DWORD PTR [esp+24]
	sub edx, edi
	je 29f
	mov ecx, edx
	sub ecx, 1
	mov eax, ecx
	and eax, 15
	sub ecx, eax
	mov ebx, DWORD PTR [esp+20]
	add ebx, edi
29:
	mov esi, ecx
	shr esi, 4
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, eax
	add edx, 272
	mov edi, DWORD PTR [esp+28]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 210f
	sub eax, 1
	and eax, 15
	add eax, 1
210:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 211f
	jmp 212f
211:
	mov ecx, edx
212:
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ecx
	mov ecx, DWORD PTR [esp+24]
	sub ecx, esi
	add esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+4]
	add edi, 288
	test ecx, ecx
	je 213f
214:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 214b
213:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2336]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2396]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2368], xmm0
	mov DWORD PTR [esp+2384], ecx
	mov DWORD PTR [esp+2388], ecx
	mov DWORD PTR [esp+2392], ecx
	mov ecx, esp
	add ecx, 2368
215:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 215b
	mov ecx, 0
	lea esp, [esp+2396]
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

vg_cmac_aes_finish_ssse3:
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
	lea esp, [esp-2332]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2336]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2340]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2344]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2348]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2352]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov esi, DWORD PTR [esp+4]
	add esi, 272
	mov edi, DWORD PTR [esp+20]
	mov ecx, 16
	test ecx, ecx
	je 20f
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 21b
20:
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, esi
	je 22f
	sub esi, 1
	and esi, 15
	add esi, 1
22:
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+20]
	mov ebx, eax
	add ebx, 288
	mov edi, DWORD PTR [esp+24]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2332]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2392]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2368], xmm0
	mov DWORD PTR [esp+2384], ecx
	mov DWORD PTR [esp+2388], ecx
	mov ecx, esp
	add ecx, 2368
23:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 23b
	mov ecx, 0
	lea esp, [esp+2392]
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

vg_cmac_aes_init:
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
	lea esp, [esp-2324]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2328]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2332]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2336]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+4]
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
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+12]
	shr ecx, 2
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
	mov edx, DWORD PTR [esp+4]
	mov eax, 0
	mov DWORD PTR [edx+272], eax
	mov DWORD PTR [edx+276], eax
	mov DWORD PTR [edx+280], eax
	mov DWORD PTR [edx+284], eax
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2324]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2376]
	test byte ptr [esp], 0
	mov DWORD PTR [esp+2368], ecx
	mov DWORD PTR [esp+2372], ecx
	mov ecx, esp
	add ecx, 2368
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+2376]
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

vg_cmac_aes_absorb:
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
	lea esp, [esp-2336]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2340]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2344]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2348]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2352]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2356]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2360]
	mov DWORD PTR [esp+24], eax
	mov eax, esp
	add eax, 32
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 20f
	sub eax, 1
	and eax, 15
	add eax, 1
20:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 21f
	jmp 22f
21:
	mov ecx, edx
22:
	mov ebx, ecx
	mov esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+4]
	add edi, 288
	add edi, eax
	test ecx, ecx
	je 23f
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 24b
23:
	mov esi, 0
	mov edx, DWORD PTR [esp+24]
	sub edx, ebx
	je 25f
	mov esi, 1
25:
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, eax
	add edx, 272
	mov ebx, eax
	add ebx, 288
	mov edi, DWORD PTR [esp+28]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 26f
	sub eax, 1
	and eax, 15
	add eax, 1
26:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, edx
28:
	mov edi, ecx
	mov ecx, 0
	mov ebx, DWORD PTR [esp+4]
	add ebx, 288
	mov edx, DWORD PTR [esp+24]
	sub edx, edi
	je 29f
	mov ecx, edx
	sub ecx, 1
	mov eax, ecx
	and eax, 15
	sub ecx, eax
	mov ebx, DWORD PTR [esp+20]
	add ebx, edi
29:
	mov esi, ecx
	shr esi, 4
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, eax
	add edx, 272
	mov edi, DWORD PTR [esp+28]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, eax
	je 210f
	sub eax, 1
	and eax, 15
	add eax, 1
210:
	mov ecx, 16
	sub ecx, eax
	mov edx, DWORD PTR [esp+24]
	cmp edx, ecx
	jb 211f
	jmp 212f
211:
	mov ecx, edx
212:
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, esi
	add esi, ecx
	mov ecx, DWORD PTR [esp+24]
	sub ecx, esi
	add esi, DWORD PTR [esp+20]
	mov edi, DWORD PTR [esp+4]
	add edi, 288
	test ecx, ecx
	je 213f
214:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 214b
213:
	mov eax, DWORD PTR [esp+28]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2336]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2396]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2368], xmm0
	mov DWORD PTR [esp+2384], ecx
	mov DWORD PTR [esp+2388], ecx
	mov DWORD PTR [esp+2392], ecx
	mov ecx, esp
	add ecx, 2368
215:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 215b
	mov ecx, 0
	lea esp, [esp+2396]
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

vg_cmac_aes_finish:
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
	lea esp, [esp-2332]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2336]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2340]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2344]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2348]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2352]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+2176], ebx
	mov DWORD PTR [eax+2180], esi
	mov DWORD PTR [eax+2184], edi
	mov esi, DWORD PTR [esp+4]
	add esi, 272
	mov edi, DWORD PTR [esp+20]
	mov ecx, 16
	test ecx, ecx
	je 20f
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 21b
20:
	mov esi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	or ecx, esi
	je 22f
	sub esi, 1
	and esi, 15
	add esi, 1
22:
	mov eax, DWORD PTR [esp+4]
	mov ecx, DWORD PTR [esp+8]
	mov edx, DWORD PTR [esp+20]
	mov ebx, eax
	add ebx, 288
	mov edi, DWORD PTR [esp+24]
	push edi
	push esi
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
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+2176]
	mov esi, DWORD PTR [eax+2180]
	mov edi, DWORD PTR [eax+2184]
	lea esp, [esp+2332]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2392]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2368], xmm0
	mov DWORD PTR [esp+2384], ecx
	mov DWORD PTR [esp+2388], ecx
	mov ecx, esp
	add ecx, 2368
23:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 23b
	mov ecx, 0
	lea esp, [esp+2392]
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
