// The functions of `src/sm4_gcm.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_gcm_init_aesni:
	push ebp
	mov ebp, esp
	lea esp, [esp-12]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esp+8], eax
	lea esp, [esp-2576]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2580]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+8], eax
	mov eax, esp
	add eax, 16
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esi+144]
	push edx
	push eax
	call {vg_sm4_expand_key_core_aesni}
	pop eax
	pop eax
	mov edx, DWORD PTR [esi+144]
	mov eax, 0
	mov DWORD PTR [edx+240], eax
	mov DWORD PTR [edx+244], eax
	mov DWORD PTR [edx+248], eax
	mov DWORD PTR [edx+252], eax
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov eax, edx
	mov edx, esi
	add edx, 96
	mov ebx, eax
	add ebx, 240
	mov edi, 1
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2576]
	pxor xmm0, xmm0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp-32]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	lea esp, [esp+32]
	lea esp, [esp+4080]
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
	lea esp, [esp+12]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_init:
	push ebp
	mov ebp, esp
	lea esp, [esp-12]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esp+8], eax
	lea esp, [esp-2576]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2580]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2584]
	mov DWORD PTR [esp+8], eax
	mov eax, esp
	add eax, 16
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esi+144]
	push edx
	push eax
	call {vg_sm4_expand_key_core}
	pop eax
	pop eax
	mov edx, DWORD PTR [esi+144]
	mov eax, 0
	mov DWORD PTR [edx+240], eax
	mov DWORD PTR [edx+244], eax
	mov DWORD PTR [edx+248], eax
	mov DWORD PTR [edx+252], eax
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov eax, edx
	mov edx, esi
	add edx, 96
	mov ebx, eax
	add ebx, 240
	mov edi, 1
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2576]
	pxor xmm0, xmm0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp-32]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	lea esp, [esp+32]
	lea esp, [esp+4080]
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
	lea esp, [esp+12]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_aesni_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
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
	je 25f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 26f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
210:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
219:
214:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_aesni_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
23:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
26:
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
	je 212f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 221f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_aesni_pclmul:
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
	lea esp, [esp-2596]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
22:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2596]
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
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_verify_aesni_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 0
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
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
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
211:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 211b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_seal_aesni_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 20f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
23:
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
	je 29f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
29:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 21f
20:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
21:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
215:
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
	je 221f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
221:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
224:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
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
	je 231f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 232f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
240:
235:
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
	je 241f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
244:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
246:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 246b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_open_aesni_pclmul:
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
	lea esp, [esp-2616]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+180], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 25f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
213:
28:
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
	je 214f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
214:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
217:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 26f
25:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
26:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
225:
220:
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
	je 226f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
226:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
229:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
237:
232:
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
	je 238f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
238:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 112
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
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
	mov DWORD PTR [esi+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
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
	je 251f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 252f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [esi+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
254:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 254b
	mov ecx, 0
	lea esp, [esp-72]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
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
	je 25f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 26f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
210:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
219:
214:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
23:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
26:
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
	je 212f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 221f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_pclmul:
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
	lea esp, [esp-2596]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
22:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2596]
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
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_verify_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 0
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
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
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
211:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 211b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_seal_pclmul:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 20f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
23:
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
	je 29f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
29:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 21f
20:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
21:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
215:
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
	je 221f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
221:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
224:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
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
	je 231f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 232f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
240:
235:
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
	je 241f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
244:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
246:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 246b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_open_pclmul:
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
	lea esp, [esp-2616]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+180], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 25f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
213:
28:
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
	je 214f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
214:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
217:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 26f
25:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
26:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
225:
220:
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
	je 226f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
226:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
229:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
237:
232:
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
	je 238f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
238:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash_pclmul}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 112
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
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
	mov DWORD PTR [esi+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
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
	je 251f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 252f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [esi+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
254:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 254b
	mov ecx, 0
	lea esp, [esp-72]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_aesni:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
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
	je 25f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 26f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
210:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
219:
214:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_aesni:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
23:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
26:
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
	je 212f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 221f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_aesni:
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
	lea esp, [esp-2596]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
22:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2596]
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
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_verify_aesni:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 0
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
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
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
211:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 211b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_seal_aesni:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 20f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
23:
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
	je 29f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
29:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 21f
20:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
21:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
215:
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
	je 221f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
221:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
224:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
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
	je 231f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 232f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
240:
235:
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
	je 241f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
244:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
246:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 246b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_open_aesni:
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
	lea esp, [esp-2616]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+180], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 25f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
213:
28:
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
	je 214f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
214:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
217:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 26f
25:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
26:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
225:
220:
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
	je 226f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
226:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
229:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
237:
232:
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
	je 238f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
238:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 112
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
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
	mov DWORD PTR [esi+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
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
	je 251f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 252f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [esi+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
254:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 254b
	mov ecx, 0
	lea esp, [esp-72]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 21f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 22f
	jmp 23f
22:
	mov ecx, eax
23:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
24:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
21:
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
	je 25f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
25:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 26f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
27:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 27b
26:
20:
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 28f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 29f
	jmp 210f
29:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 211f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
212:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 212b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
210:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 213f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 214f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, eax
216:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
217:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 217b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 218f
	jmp 219f
218:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
219:
214:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 221f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
222:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
213:
28:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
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
	mov eax, DWORD PTR [esi+172]
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esi+160]
	or eax, DWORD PTR [esi+164]
	je 21f
	jmp 22f
21:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
24:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 24b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
23:
22:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 25f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 26f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 27f
	jmp 28f
27:
	mov ecx, eax
28:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 210f
	jmp 211f
210:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
211:
26:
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
	je 212f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 213f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
214:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 214b
213:
25:
20:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+160]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 215f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 216f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 217f
	jmp 218f
217:
	mov ecx, eax
218:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
219:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 219b
216:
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
	je 220f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
220:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 221f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
222:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 222b
221:
215:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
223:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 223b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_stream_finish:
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
	lea esp, [esp-2596]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2600]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+28], eax
	mov eax, esp
	add eax, 36
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 20f
	jmp 21f
20:
	mov eax, ecx
21:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 22f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
23:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
22:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2596]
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
	lea esp, [esp-52]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	lea esp, [esp+52]
	lea esp, [esp+4080]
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

vg_sm4_gcm_stream_verify:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+216], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+180], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
25:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 25b
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+152]
	mov edx, DWORD PTR [esi+160]
	or edx, DWORD PTR [esi+164]
	je 26f
	jmp 27f
26:
	mov eax, ecx
27:
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 28f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
29:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 29b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+156]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+160]
	mov ecx, DWORD PTR [esi+164]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 0
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
210:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 210b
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
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
211:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 211b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_seal:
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
	lea esp, [esp-2600]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2604]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2608]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2612]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2616]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+32], eax
	mov eax, esp
	add eax, 40
	mov DWORD PTR [esp+36], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 20f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 22f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 23f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 24f
	jmp 25f
24:
	mov ecx, eax
25:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
26:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 26b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 27f
	jmp 28f
27:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
28:
23:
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
	je 29f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
29:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 210f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
210:
22:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 212f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
213:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 213b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
212:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 21f
20:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
21:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 214f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 215f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 216f
	jmp 217f
216:
	mov ecx, eax
217:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 219f
	jmp 220f
219:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
220:
215:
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
	je 221f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
221:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 222f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
222:
214:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 224f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
225:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 225b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
224:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 226f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 227f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 228f
	jmp 229f
228:
	mov ecx, eax
229:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
230:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
227:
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
	je 231f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
231:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 232f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
233:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 233b
232:
226:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 234f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 235f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 236f
	jmp 237f
236:
	mov ecx, eax
237:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
238:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 238b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 239f
	jmp 240f
239:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
240:
235:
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
	je 241f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 242f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
242:
234:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 244f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
245:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 245b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
244:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi], eax
	mov DWORD PTR [esi+4], ecx
	mov DWORD PTR [esi+8], edx
	mov DWORD PTR [esi+12], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 0
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esi]
	mov ecx, DWORD PTR [esi+4]
	mov edx, DWORD PTR [esi+8]
	mov ebx, DWORD PTR [esi+12]
	mov edi, DWORD PTR [esi+212]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ecx
	mov DWORD PTR [edi+8], edx
	mov DWORD PTR [edi+12], ebx
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2600]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
246:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 246b
	mov ecx, 0
	lea esp, [esp-56]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	mov DWORD PTR [esp+48], ecx
	mov DWORD PTR [esp+52], ecx
	lea esp, [esp+56]
	lea esp, [esp+4080]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6

vg_sm4_gcm_open:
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
	lea esp, [esp-2616]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+2620]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+2624]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+2628]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+2632]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+2636]
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+2640]
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+2644]
	mov DWORD PTR [esp+28], eax
	mov eax, DWORD PTR [esp+2648]
	mov DWORD PTR [esp+32], eax
	mov eax, DWORD PTR [esp+2652]
	mov DWORD PTR [esp+36], eax
	mov eax, esp
	add eax, 44
	mov DWORD PTR [esp+40], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [eax+128], ebx
	mov DWORD PTR [eax+132], esi
	mov DWORD PTR [eax+136], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+192], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [esp+32]
	mov DWORD PTR [esi+212], eax
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esi+180], eax
	mov eax, esi
	add eax, 16
	mov DWORD PTR [esi+216], eax
	mov eax, 0
	mov DWORD PTR [esi+188], eax
	mov ecx, 0
	mov ebx, DWORD PTR [esi+180]
	cmp ebx, 4
	jb 20f
	cmp ebx, 17
	jb 21f
	jmp 22f
21:
	mov ecx, 1
22:
20:
	test ecx, ecx
	je 23f
	mov eax, DWORD PTR [esi+192]
	cmp eax, 12
	je 25f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], eax
	mov DWORD PTR [ebx+8], eax
	mov DWORD PTR [ebx+12], eax
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 27f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 28f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 29f
	jmp 210f
29:
	mov ecx, eax
210:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
211:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 211b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 212f
	jmp 213f
212:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
213:
28:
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
	je 214f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
214:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 215f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
216:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 216b
215:
27:
	mov eax, DWORD PTR [esi+192]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 217f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
218:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 218b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
217:
	mov eax, DWORD PTR [esi+188]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+192]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 0
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	jmp 26f
25:
	mov edi, DWORD PTR [esi+272]
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi]
	mov ecx, DWORD PTR [edi+4]
	mov edx, DWORD PTR [edi+8]
	mov DWORD PTR [ebx], eax
	mov DWORD PTR [ebx+4], ecx
	mov DWORD PTR [ebx+8], edx
	mov eax, 16777216
	mov DWORD PTR [ebx+12], eax
26:
	mov ebx, DWORD PTR [esi+216]
	mov eax, DWORD PTR [ebx]
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, 0
	mov DWORD PTR [ebx+16], eax
	mov DWORD PTR [ebx+20], eax
	mov DWORD PTR [ebx+24], eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [esi+176]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+152]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 219f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 220f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 221f
	jmp 222f
221:
	mov ecx, eax
222:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
223:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 223b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 224f
	jmp 225f
224:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
225:
220:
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
	je 226f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
226:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 227f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
228:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 228b
227:
219:
	mov eax, DWORD PTR [esi+152]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 229f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
230:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 230b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
229:
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 231f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 232f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 233f
	jmp 234f
233:
	mov ecx, eax
234:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+280]
	add eax, ecx
	mov DWORD PTR [esi+280], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
235:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 235b
	mov eax, DWORD PTR [esi+280]
	cmp eax, 16
	je 236f
	jmp 237f
236:
	mov ebx, DWORD PTR [esi+216]
	add ebx, 32
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
237:
232:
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
	je 238f
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
238:
	mov ecx, DWORD PTR [esi+276]
	test ecx, ecx
	je 239f
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 32
240:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 240b
239:
231:
	mov eax, DWORD PTR [esi+172]
	and eax, 15
	mov DWORD PTR [esi+280], eax
	mov ecx, DWORD PTR [esi+280]
	test ecx, ecx
	je 241f
	mov eax, 0
	mov DWORD PTR [esi+96], eax
	mov DWORD PTR [esi+100], eax
	mov DWORD PTR [esi+104], eax
	mov DWORD PTR [esi+108], eax
	mov edi, DWORD PTR [esi+216]
	add edi, 32
	mov edx, esi
	add edx, 96
242:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 242b
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
241:
	mov eax, DWORD PTR [esi+152]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+96], ecx
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+172]
	mov ecx, DWORD PTR [esi+188]
	add ecx, ecx
	add ecx, ecx
	add ecx, ecx
	mov edx, eax
	shr edx, 29
	add ecx, edx
	add eax, eax
	add eax, eax
	add eax, eax
	bswap ecx
	bswap eax
	mov DWORD PTR [esi+104], ecx
	mov DWORD PTR [esi+108], eax
	mov ebx, esi
	add ebx, 96
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	add eax, 240
	mov edx, DWORD PTR [esi+216]
	add edx, 16
	add esi, 512
	push esi
	push edi
	push ebx
	push edx
	push eax
	call {vg_ghash}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	sub esi, 512
	mov edi, DWORD PTR [esi+216]
	mov eax, DWORD PTR [edi+16]
	mov ecx, DWORD PTR [edi+20]
	mov edx, DWORD PTR [edi+24]
	mov ebx, DWORD PTR [edi+28]
	mov DWORD PTR [esi+112], eax
	mov DWORD PTR [esi+116], ecx
	mov DWORD PTR [esi+120], edx
	mov DWORD PTR [esi+124], ebx
	mov edx, edi
	mov ebx, esi
	add ebx, 112
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 0
	mov DWORD PTR [esi+196], eax
	mov DWORD PTR [esi+200], eax
	mov DWORD PTR [esi+204], eax
	mov DWORD PTR [esi+208], eax
	mov edi, DWORD PTR [esi+212]
	mov edx, esi
	add edx, 196
	mov ecx, DWORD PTR [esi+180]
243:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 243b
	mov eax, 0
	mov DWORD PTR [esi+240], eax
	mov DWORD PTR [esi+244], eax
	mov DWORD PTR [esi+248], eax
	mov DWORD PTR [esi+252], eax
	mov edi, esi
	add edi, 112
	mov edx, esi
	add edx, 240
	mov ecx, DWORD PTR [esi+180]
244:
	movzx eax, BYTE PTR [edi]
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 244b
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
	mov DWORD PTR [esi+184], eax
	test eax, eax
	je 245f
	mov eax, DWORD PTR [esi+168]
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+172]
	mov DWORD PTR [esi+276], eax
	mov eax, 0
	mov DWORD PTR [esi+280], eax
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 246f
	mov eax, DWORD PTR [esi+280]
	test eax, eax
	je 247f
	mov ecx, 16
	sub ecx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	cmp eax, ecx
	jb 248f
	jmp 249f
248:
	mov ecx, eax
249:
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	add edx, DWORD PTR [esi+280]
	mov eax, DWORD PTR [esi+276]
	sub eax, ecx
	mov DWORD PTR [esi+276], eax
	mov eax, edi
	add eax, ecx
	mov DWORD PTR [esi+272], eax
250:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 250b
247:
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
	je 251f
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
251:
	mov eax, DWORD PTR [esi+276]
	test eax, eax
	je 252f
	mov ebx, DWORD PTR [esi+216]
	mov eax, 0
	mov DWORD PTR [ebx+64], eax
	mov DWORD PTR [ebx+68], eax
	mov DWORD PTR [ebx+72], eax
	mov DWORD PTR [ebx+76], eax
	add ebx, 64
	mov edi, 1
	mov eax, DWORD PTR [esi+144]
	mov edx, DWORD PTR [esi+216]
	add edx, 48
	push edi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr32}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esi+272]
	mov edx, DWORD PTR [esi+216]
	add edx, 64
	mov ecx, DWORD PTR [esi+276]
253:
	movzx eax, BYTE PTR [edx]
	movzx ebx, BYTE PTR [edi]
	xor eax, ebx
	mov BYTE PTR [edi], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 253b
252:
246:
245:
	mov eax, DWORD PTR [esi+184]
	jmp 24f
23:
	mov eax, 0
24:
	mov ebx, DWORD PTR [esi+128]
	mov edi, DWORD PTR [esi+136]
	mov esi, DWORD PTR [esi+132]
	lea esp, [esp+2616]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-4080]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp+4032], xmm0
	movdqu XMMWORD PTR [esp+4048], xmm0
	movdqu XMMWORD PTR [esp+4064], xmm0
	mov ecx, esp
	add ecx, 4032
254:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 254b
	mov ecx, 0
	lea esp, [esp-72]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	mov DWORD PTR [esp+64], ecx
	mov DWORD PTR [esp+68], ecx
	lea esp, [esp+72]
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
	lea esp, [esp+44]
	pop ebp
	ret
	.p2align 6
