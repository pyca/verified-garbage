// The functions of `src/aes_ccm.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ccm_seal_aesni:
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
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+180], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 14
	sub eax, DWORD PTR [esi+156]
	mov BYTE PTR [esi+48], al
	mov edi, DWORD PTR [esi+152]
	mov edx, esi
	add edx, 49
	mov ecx, DWORD PTR [esi+156]
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esi+180]
	sub eax, 2
	add eax, eax
	add eax, eax
	mov ecx, 14
	sub ecx, DWORD PTR [esi+156]
	add eax, ecx
	mov ecx, DWORD PTR [esi+164]
	test ecx, ecx
	je 21f
	add eax, 64
21:
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+32], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+36], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+40], ecx
	mov BYTE PTR [esi+32], al
	mov eax, DWORD PTR [esi+172]
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+276], eax
	test eax, eax
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+276]
	cmp eax, 65280
	jb 23f
	mov ecx, 65279
	mov DWORD PTR [esi+32], ecx
	bswap eax
	mov DWORD PTR [esi+34], eax
	mov eax, 6
	mov DWORD PTR [esi+280], eax
	jmp 24f
23:
	bswap eax
	shr eax, 16
	mov DWORD PTR [esi+32], eax
	mov eax, 2
	mov DWORD PTR [esi+280], eax
24:
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 25f
	jmp 26f
25:
	mov ecx, eax
26:
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 28f
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	add esi, 384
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
	sub esi, 384
28:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
29:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 211f
	mov DWORD PTR [esi+288], ebx
	mov DWORD PTR [esi+292], edi
	mov eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
212:
	mov edi, DWORD PTR [esi+292]
	cmp edi, 6
	jb 213f
	mov edi, 6
213:
	mov DWORD PTR [esi+296], edi
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+296]
	mov ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, DWORD PTR [esi+288]
	mov DWORD PTR [esi+288], ecx
	mov ecx, DWORD PTR [esi+292]
	sub ecx, eax
	mov DWORD PTR [esi+292], ecx
	jne 212b
211:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 214f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
215:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 215b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
214:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 216f
	mov eax, DWORD PTR [esi+172]
	shr eax, 4
	add eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 80
	mov ecx, DWORD PTR [esi+276]
217:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
216:
	mov eax, 0
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, esi
	mov edx, DWORD PTR [esi+212]
	mov ecx, DWORD PTR [esi+180]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2668]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	mov DWORD PTR [esp+2656], ecx
	mov DWORD PTR [esp+2660], ecx
	mov DWORD PTR [esp+2664], ecx
	mov ecx, esp
	add ecx, 2624
219:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 219b
	mov ecx, 0
	lea esp, [esp+2668]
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
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ccm_open_aesni:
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
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+180], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 14
	sub eax, DWORD PTR [esi+156]
	mov BYTE PTR [esi+48], al
	mov edi, DWORD PTR [esi+152]
	mov edx, esi
	add edx, 49
	mov ecx, DWORD PTR [esi+156]
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esi+180]
	sub eax, 2
	add eax, eax
	add eax, eax
	mov ecx, 14
	sub ecx, DWORD PTR [esi+156]
	add eax, ecx
	mov ecx, DWORD PTR [esi+164]
	test ecx, ecx
	je 21f
	add eax, 64
21:
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+32], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+36], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+40], ecx
	mov BYTE PTR [esi+32], al
	mov eax, DWORD PTR [esi+172]
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+276], eax
	test eax, eax
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+276]
	cmp eax, 65280
	jb 23f
	mov ecx, 65279
	mov DWORD PTR [esi+32], ecx
	bswap eax
	mov DWORD PTR [esi+34], eax
	mov eax, 6
	mov DWORD PTR [esi+280], eax
	jmp 24f
23:
	bswap eax
	shr eax, 16
	mov DWORD PTR [esi+32], eax
	mov eax, 2
	mov DWORD PTR [esi+280], eax
24:
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 25f
	jmp 26f
25:
	mov ecx, eax
26:
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 28f
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	add esi, 384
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
	sub esi, 384
28:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
29:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 211f
	mov DWORD PTR [esi+288], ebx
	mov DWORD PTR [esi+292], edi
	mov eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
212:
	mov edi, DWORD PTR [esi+292]
	cmp edi, 6
	jb 213f
	mov edi, 6
213:
	mov DWORD PTR [esi+296], edi
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+296]
	mov ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, DWORD PTR [esi+288]
	mov DWORD PTR [esi+288], ecx
	mov ecx, DWORD PTR [esi+292]
	sub ecx, eax
	mov DWORD PTR [esi+292], ecx
	jne 212b
211:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 214f
	mov eax, DWORD PTR [esi+172]
	shr eax, 4
	add eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 80
	mov ecx, DWORD PTR [esi+276]
215:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 215b
214:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 216f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
216:
	mov eax, 0
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 96
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
219:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
	mov eax, DWORD PTR [esi+240]
	xor eax, DWORD PTR [esi+196]
	mov ecx, DWORD PTR [esi+244]
	xor ecx, DWORD PTR [esi+200]
	or eax, ecx
	mov ecx, DWORD PTR [esi+248]
	xor ecx, DWORD PTR [esi+204]
	or eax, ecx
	mov ecx, DWORD PTR [esi+252]
	xor ecx, DWORD PTR [esi+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+172]
	test ecx, ecx
	je 220f
	mov ebx, 0
	sub ebx, DWORD PTR [esi+176]
	mov edi, DWORD PTR [esi+168]
	cmp ecx, 16
	jb 221f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
222:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 222b
	pxor xmm1, xmm1
221:
	cmp ecx, 4
	jb 223f
224:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 224b
223:
	test ecx, ecx
	je 225f
226:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 226b
225:
220:
	mov eax, DWORD PTR [esi+176]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2668]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	mov DWORD PTR [esp+2656], ecx
	mov DWORD PTR [esp+2660], ecx
	mov DWORD PTR [esp+2664], ecx
	mov ecx, esp
	add ecx, 2624
227:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 227b
	mov ecx, 0
	lea esp, [esp+2668]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ccm_seal_ssse3:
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
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+180], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 14
	sub eax, DWORD PTR [esi+156]
	mov BYTE PTR [esi+48], al
	mov edi, DWORD PTR [esi+152]
	mov edx, esi
	add edx, 49
	mov ecx, DWORD PTR [esi+156]
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esi+180]
	sub eax, 2
	add eax, eax
	add eax, eax
	mov ecx, 14
	sub ecx, DWORD PTR [esi+156]
	add eax, ecx
	mov ecx, DWORD PTR [esi+164]
	test ecx, ecx
	je 21f
	add eax, 64
21:
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+32], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+36], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+40], ecx
	mov BYTE PTR [esi+32], al
	mov eax, DWORD PTR [esi+172]
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+276], eax
	test eax, eax
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+276]
	cmp eax, 65280
	jb 23f
	mov ecx, 65279
	mov DWORD PTR [esi+32], ecx
	bswap eax
	mov DWORD PTR [esi+34], eax
	mov eax, 6
	mov DWORD PTR [esi+280], eax
	jmp 24f
23:
	bswap eax
	shr eax, 16
	mov DWORD PTR [esi+32], eax
	mov eax, 2
	mov DWORD PTR [esi+280], eax
24:
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 25f
	jmp 26f
25:
	mov ecx, eax
26:
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 28f
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	add esi, 384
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
	sub esi, 384
28:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
29:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 211f
	mov DWORD PTR [esi+288], ebx
	mov DWORD PTR [esi+292], edi
	mov eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
212:
	mov edi, DWORD PTR [esi+292]
	mov DWORD PTR [esi+296], edi
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+296]
	mov ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, DWORD PTR [esi+288]
	mov DWORD PTR [esi+288], ecx
	mov ecx, DWORD PTR [esi+292]
	sub ecx, eax
	mov DWORD PTR [esi+292], ecx
	jne 212b
211:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
213:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov eax, DWORD PTR [esi+172]
	shr eax, 4
	add eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 80
	mov ecx, DWORD PTR [esi+276]
216:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
	mov eax, 0
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, esi
	mov edx, DWORD PTR [esi+212]
	mov ecx, DWORD PTR [esi+180]
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2668]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	mov DWORD PTR [esp+2656], ecx
	mov DWORD PTR [esp+2660], ecx
	mov DWORD PTR [esp+2664], ecx
	mov ecx, esp
	add ecx, 2624
218:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 218b
	mov ecx, 0
	lea esp, [esp+2668]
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
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ccm_open_ssse3:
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
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+180], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 14
	sub eax, DWORD PTR [esi+156]
	mov BYTE PTR [esi+48], al
	mov edi, DWORD PTR [esi+152]
	mov edx, esi
	add edx, 49
	mov ecx, DWORD PTR [esi+156]
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esi+180]
	sub eax, 2
	add eax, eax
	add eax, eax
	mov ecx, 14
	sub ecx, DWORD PTR [esi+156]
	add eax, ecx
	mov ecx, DWORD PTR [esi+164]
	test ecx, ecx
	je 21f
	add eax, 64
21:
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+32], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+36], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+40], ecx
	mov BYTE PTR [esi+32], al
	mov eax, DWORD PTR [esi+172]
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+276], eax
	test eax, eax
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+276]
	cmp eax, 65280
	jb 23f
	mov ecx, 65279
	mov DWORD PTR [esi+32], ecx
	bswap eax
	mov DWORD PTR [esi+34], eax
	mov eax, 6
	mov DWORD PTR [esi+280], eax
	jmp 24f
23:
	bswap eax
	shr eax, 16
	mov DWORD PTR [esi+32], eax
	mov eax, 2
	mov DWORD PTR [esi+280], eax
24:
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 25f
	jmp 26f
25:
	mov ecx, eax
26:
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 28f
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	add esi, 384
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
	sub esi, 384
28:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
29:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 211f
	mov DWORD PTR [esi+288], ebx
	mov DWORD PTR [esi+292], edi
	mov eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
212:
	mov edi, DWORD PTR [esi+292]
	mov DWORD PTR [esi+296], edi
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+296]
	mov ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, DWORD PTR [esi+288]
	mov DWORD PTR [esi+288], ecx
	mov ecx, DWORD PTR [esi+292]
	sub ecx, eax
	mov DWORD PTR [esi+292], ecx
	jne 212b
211:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov eax, DWORD PTR [esi+172]
	shr eax, 4
	add eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 80
	mov ecx, DWORD PTR [esi+276]
214:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
215:
	mov eax, 0
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 96
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [esi+240]
	xor eax, DWORD PTR [esi+196]
	mov ecx, DWORD PTR [esi+244]
	xor ecx, DWORD PTR [esi+200]
	or eax, ecx
	mov ecx, DWORD PTR [esi+248]
	xor ecx, DWORD PTR [esi+204]
	or eax, ecx
	mov ecx, DWORD PTR [esi+252]
	xor ecx, DWORD PTR [esi+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+172]
	test ecx, ecx
	je 219f
	mov ebx, 0
	sub ebx, DWORD PTR [esi+176]
	mov edi, DWORD PTR [esi+168]
	cmp ecx, 16
	jb 220f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
221:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 221b
	pxor xmm1, xmm1
220:
	cmp ecx, 4
	jb 222f
223:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 223b
222:
	test ecx, ecx
	je 224f
225:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 225b
224:
219:
	mov eax, DWORD PTR [esi+176]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2668]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	mov DWORD PTR [esp+2656], ecx
	mov DWORD PTR [esp+2660], ecx
	mov DWORD PTR [esp+2664], ecx
	mov ecx, esp
	add ecx, 2624
226:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 226b
	mov ecx, 0
	lea esp, [esp+2668]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ccm_seal:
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
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+180], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 14
	sub eax, DWORD PTR [esi+156]
	mov BYTE PTR [esi+48], al
	mov edi, DWORD PTR [esi+152]
	mov edx, esi
	add edx, 49
	mov ecx, DWORD PTR [esi+156]
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esi+180]
	sub eax, 2
	add eax, eax
	add eax, eax
	mov ecx, 14
	sub ecx, DWORD PTR [esi+156]
	add eax, ecx
	mov ecx, DWORD PTR [esi+164]
	test ecx, ecx
	je 21f
	add eax, 64
21:
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+32], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+36], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+40], ecx
	mov BYTE PTR [esi+32], al
	mov eax, DWORD PTR [esi+172]
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], eax
	mov DWORD PTR [esi+8], eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+276], eax
	test eax, eax
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+276]
	cmp eax, 65280
	jb 23f
	mov ecx, 65279
	mov DWORD PTR [esi+32], ecx
	bswap eax
	mov DWORD PTR [esi+34], eax
	mov eax, 6
	mov DWORD PTR [esi+280], eax
	jmp 24f
23:
	bswap eax
	shr eax, 16
	mov DWORD PTR [esi+32], eax
	mov eax, 2
	mov DWORD PTR [esi+280], eax
24:
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 25f
	jmp 26f
25:
	mov ecx, eax
26:
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 28f
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	add esi, 384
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
	sub esi, 384
28:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
29:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 211f
	mov DWORD PTR [esi+288], ebx
	mov DWORD PTR [esi+292], edi
	mov eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
212:
	mov edi, DWORD PTR [esi+292]
	mov DWORD PTR [esi+296], edi
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+296]
	mov ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, DWORD PTR [esi+288]
	mov DWORD PTR [esi+288], ecx
	mov ecx, DWORD PTR [esi+292]
	sub ecx, eax
	mov DWORD PTR [esi+292], ecx
	jne 212b
211:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 0
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
213:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov eax, DWORD PTR [esi+172]
	shr eax, 4
	add eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 80
	mov ecx, DWORD PTR [esi+276]
216:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
	mov eax, 0
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, esi
	mov edx, DWORD PTR [esi+212]
	mov ecx, DWORD PTR [esi+180]
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2668]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	mov DWORD PTR [esp+2656], ecx
	mov DWORD PTR [esp+2660], ecx
	mov DWORD PTR [esp+2664], ecx
	mov ecx, esp
	add ecx, 2624
218:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 218b
	mov ecx, 0
	lea esp, [esp+2668]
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
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+40], ecx
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_aes_ccm_open:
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
	mov eax, DWORD PTR [esp+80]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+84]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+88]
	mov DWORD PTR [esp+40], eax
	lea esp, [esp-2608]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+40], eax
	mov eax, esp
	add eax, 48
	mov DWORD PTR [esp+44], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esi+180], eax
	mov eax, 0
	mov DWORD PTR [esi+48], eax
	mov DWORD PTR [esi+52], eax
	mov DWORD PTR [esi+56], eax
	mov DWORD PTR [esi+60], eax
	mov eax, 14
	sub eax, DWORD PTR [esi+156]
	mov BYTE PTR [esi+48], al
	mov edi, DWORD PTR [esi+152]
	mov edx, esi
	add edx, 49
	mov ecx, DWORD PTR [esi+156]
20:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esi+180]
	sub eax, 2
	add eax, eax
	add eax, eax
	mov ecx, 14
	sub ecx, DWORD PTR [esi+156]
	add eax, ecx
	mov ecx, DWORD PTR [esi+164]
	test ecx, ecx
	je 21f
	add eax, 64
21:
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+32], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+36], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+40], ecx
	mov BYTE PTR [esi+32], al
	mov eax, DWORD PTR [esi+172]
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+44], eax
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+160]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+164]
	mov DWORD PTR [esi+276], eax
	test eax, eax
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+276]
	cmp eax, 65280
	jb 23f
	mov ecx, 65279
	mov DWORD PTR [esi+32], ecx
	bswap eax
	mov DWORD PTR [esi+34], eax
	mov eax, 6
	mov DWORD PTR [esi+280], eax
	jmp 24f
23:
	bswap eax
	shr eax, 16
	mov DWORD PTR [esi+32], eax
	mov eax, 2
	mov DWORD PTR [esi+280], eax
24:
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 25f
	jmp 26f
25:
	mov ecx, eax
26:
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
27:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 28f
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	add esi, 384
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
	sub esi, 384
28:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 29f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
29:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov ebx, DWORD PTR [esi+272]
	mov edi, DWORD PTR [esi+276]
	shr edi, 4
	mov eax, DWORD PTR [esi+276]
	mov edx, eax
	and edx, 15
	mov DWORD PTR [esi+276], edx
	sub eax, edx
	add eax, ebx
	mov DWORD PTR [esi+272], eax
	test edi, edi
	je 211f
	mov DWORD PTR [esi+288], ebx
	mov DWORD PTR [esi+292], edi
	mov eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
212:
	mov edi, DWORD PTR [esi+292]
	mov DWORD PTR [esi+296], edi
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, DWORD PTR [esi+288]
	mov edi, DWORD PTR [esi+296]
	add esi, 384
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
	sub esi, 384
	mov eax, DWORD PTR [esi+296]
	mov ecx, eax
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	add ecx, DWORD PTR [esi+288]
	mov DWORD PTR [esi+288], ecx
	mov ecx, DWORD PTR [esi+292]
	sub ecx, eax
	mov DWORD PTR [esi+292], ecx
	jne 212b
211:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov eax, DWORD PTR [esi+172]
	shr eax, 4
	add eax, 1
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, 0
	mov DWORD PTR [esi+80], eax
	mov DWORD PTR [esi+84], eax
	mov DWORD PTR [esi+88], eax
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 80
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 80
	mov ecx, DWORD PTR [esi+276]
214:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov eax, 0
	mov DWORD PTR [esi+32], eax
	mov DWORD PTR [esi+36], eax
	mov DWORD PTR [esi+40], eax
	mov DWORD PTR [esi+44], eax
	mov edi, DWORD PTR [esi+272]
	mov edx, esi
	add edx, 32
	mov ecx, DWORD PTR [esi+276]
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 96
	mov ebx, esi
	add ebx, 32
	mov edi, 1
	add esi, 384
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
	sub esi, 384
215:
	mov eax, 0
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+64], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+72], ecx
	bswap eax
	or eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+144]
	mov ecx, DWORD PTR [esi+148]
	mov edx, esi
	add edx, 64
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	add esi, 384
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
	sub esi, 384
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 96
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [esi+240]
	xor eax, DWORD PTR [esi+196]
	mov ecx, DWORD PTR [esi+244]
	xor ecx, DWORD PTR [esi+200]
	or eax, ecx
	mov ecx, DWORD PTR [esi+248]
	xor ecx, DWORD PTR [esi+204]
	or eax, ecx
	mov ecx, DWORD PTR [esi+252]
	xor ecx, DWORD PTR [esi+208]
	or eax, ecx
	cmp eax, 1
	mov eax, 0
	adc eax, 0
	mov DWORD PTR [esi+176], eax
	mov ecx, DWORD PTR [esi+172]
	test ecx, ecx
	je 219f
	mov ebx, 0
	sub ebx, DWORD PTR [esi+176]
	mov edi, DWORD PTR [esi+168]
	cmp ecx, 16
	jb 220f
	movd xmm0, ebx
	pshufd xmm0, xmm0, 0
221:
	movdqu xmm1, XMMWORD PTR [edi]
	pand xmm1, xmm0
	movdqu XMMWORD PTR [edi], xmm1
	add edi, 16
	sub ecx, 16
	cmp ecx, 16
	jae 221b
	pxor xmm1, xmm1
220:
	cmp ecx, 4
	jb 222f
223:
	mov edx, DWORD PTR [edi]
	and edx, ebx
	mov DWORD PTR [edi], edx
	add edi, 4
	sub ecx, 4
	cmp ecx, 4
	jae 223b
222:
	test ecx, ecx
	je 224f
225:
	movzx edx, BYTE PTR [edi]
	and edx, ebx
	mov BYTE PTR [edi], dl
	add edi, 1
	sub ecx, 1
	jne 225b
224:
219:
	mov eax, DWORD PTR [esi+176]
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2608]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-2668]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+2624], xmm0
	movdqu XMMWORD PTR [esp+2640], xmm0
	mov DWORD PTR [esp+2656], ecx
	mov DWORD PTR [esp+2660], ecx
	mov DWORD PTR [esp+2664], ecx
	mov ecx, esp
	add ecx, 2624
226:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 226b
	mov ecx, 0
	lea esp, [esp+2668]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
