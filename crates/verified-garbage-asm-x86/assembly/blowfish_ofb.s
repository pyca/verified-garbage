// The functions of `src/blowfish_ofb.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_ofb_ssse3:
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
	lea esp, [esp-452]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+456]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+460]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+464]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+468]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+384], ebx
	mov DWORD PTR [eax+388], esi
	mov DWORD PTR [eax+392], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+404], eax
	test eax, eax
	je 20f
21:
	mov esi, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+404]
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [edi+20], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, DWORD PTR [edi+16]
	bswap edx
	mov ebx, DWORD PTR [edi+20]
	bswap ebx
	call {vg_blowfish_encrypt_block_ssse3}
	bswap ecx
	bswap edx
	mov DWORD PTR [edi+16], ecx
	mov DWORD PTR [edi+20], edx
	mov esi, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+404]
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+16]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+20]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub edx, 1
	mov DWORD PTR [edi+400], esi
	mov DWORD PTR [edi+404], edx
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+384]
	mov esi, DWORD PTR [edi+388]
	mov edi, DWORD PTR [edi+392]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+24], xmm0
	movdqu XMMWORD PTR [esp+40], xmm0
	movdqu XMMWORD PTR [esp+56], xmm0
	movdqu XMMWORD PTR [esp+72], xmm0
	movdqu XMMWORD PTR [esp+88], xmm0
	movdqu XMMWORD PTR [esp+104], xmm0
	movdqu XMMWORD PTR [esp+120], xmm0
	movdqu XMMWORD PTR [esp+136], xmm0
	movdqu XMMWORD PTR [esp+152], xmm0
	movdqu XMMWORD PTR [esp+168], xmm0
	movdqu XMMWORD PTR [esp+184], xmm0
	movdqu XMMWORD PTR [esp+200], xmm0
	movdqu XMMWORD PTR [esp+216], xmm0
	movdqu XMMWORD PTR [esp+232], xmm0
	movdqu XMMWORD PTR [esp+248], xmm0
	movdqu XMMWORD PTR [esp+264], xmm0
	movdqu XMMWORD PTR [esp+280], xmm0
	movdqu XMMWORD PTR [esp+296], xmm0
	movdqu XMMWORD PTR [esp+312], xmm0
	movdqu XMMWORD PTR [esp+328], xmm0
	movdqu XMMWORD PTR [esp+344], xmm0
	movdqu XMMWORD PTR [esp+360], xmm0
	movdqu XMMWORD PTR [esp+376], xmm0
	movdqu XMMWORD PTR [esp+392], xmm0
	movdqu XMMWORD PTR [esp+408], xmm0
	movdqu XMMWORD PTR [esp+424], xmm0
	mov DWORD PTR [esp+440], ecx
	mov DWORD PTR [esp+444], ecx
	lea esp, [esp+452]
	lea esp, [esp-460]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+456], ecx
	lea esp, [esp+460]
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

vg_blowfish_ofb:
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
	lea esp, [esp-112]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+48], ebx
	mov DWORD PTR [eax+52], esi
	mov DWORD PTR [eax+56], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+64], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+68], eax
	test eax, eax
	je 20f
21:
	mov esi, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+68]
	mov eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+40], eax
	mov eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+44], eax
	mov eax, edi
	mov ebx, eax
	add ebx, 40
	mov DWORD PTR [eax+32], ebx
	mov ebx, DWORD PTR [eax+32]
	mov ecx, DWORD PTR [ebx]
	bswap ecx
	mov DWORD PTR [eax+16], ecx
	mov ecx, DWORD PTR [ebx+4]
	bswap ecx
	mov DWORD PTR [eax+20], ecx
	call {vg_blowfish_encrypt_block}
	mov ecx, DWORD PTR [eax+16]
	bswap ecx
	mov DWORD PTR [eax+40], ecx
	mov ecx, DWORD PTR [eax+20]
	bswap ecx
	mov DWORD PTR [eax+44], ecx
	mov edi, eax
	mov esi, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+68]
	mov eax, DWORD PTR [edi+40]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [edi+44]
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+40]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+44]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub edx, 1
	mov DWORD PTR [edi+64], esi
	mov DWORD PTR [edi+68], edx
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+72]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+76]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+48]
	mov esi, DWORD PTR [edi+52]
	mov edi, DWORD PTR [edi+56]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+24], xmm0
	movdqu XMMWORD PTR [esp+40], xmm0
	movdqu XMMWORD PTR [esp+56], xmm0
	movdqu XMMWORD PTR [esp+72], xmm0
	movdqu XMMWORD PTR [esp+88], xmm0
	mov DWORD PTR [esp+104], ecx
	mov DWORD PTR [esp+108], ecx
	lea esp, [esp+112]
	lea esp, [esp-116]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	lea esp, [esp+116]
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

vg_blowfish_ofb_final_ssse3:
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
	lea esp, [esp-452]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+456]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+460]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+464]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+468]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+384], ebx
	mov DWORD PTR [eax+388], esi
	mov DWORD PTR [eax+392], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+404], eax
	test eax, eax
	je 20f
21:
	mov esi, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+404]
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [edi+20], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, DWORD PTR [edi+16]
	bswap edx
	mov ebx, DWORD PTR [edi+20]
	bswap ebx
	call {vg_blowfish_encrypt_block_ssse3}
	bswap ecx
	bswap edx
	mov DWORD PTR [edi+16], ecx
	mov DWORD PTR [edi+20], edx
	mov esi, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+404]
	cmp edx, 8
	jb 22f
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+16]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+20]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub edx, 8
	mov DWORD PTR [edi+400], esi
	mov DWORD PTR [edi+404], edx
	jmp 23f
22:
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+412], eax
	mov ebx, edi
	add ebx, 16
24:
	movzx eax, BYTE PTR [ebx]
	movzx ecx, BYTE PTR [esi]
	xor ecx, eax
	mov BYTE PTR [esi], cl
	add ebx, 1
	add esi, 1
	sub edx, 1
	jne 24b
	mov DWORD PTR [edi+400], esi
	mov DWORD PTR [edi+404], edx
23:
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+384]
	mov esi, DWORD PTR [edi+388]
	mov edi, DWORD PTR [edi+392]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+24], xmm0
	movdqu XMMWORD PTR [esp+40], xmm0
	movdqu XMMWORD PTR [esp+56], xmm0
	movdqu XMMWORD PTR [esp+72], xmm0
	movdqu XMMWORD PTR [esp+88], xmm0
	movdqu XMMWORD PTR [esp+104], xmm0
	movdqu XMMWORD PTR [esp+120], xmm0
	movdqu XMMWORD PTR [esp+136], xmm0
	movdqu XMMWORD PTR [esp+152], xmm0
	movdqu XMMWORD PTR [esp+168], xmm0
	movdqu XMMWORD PTR [esp+184], xmm0
	movdqu XMMWORD PTR [esp+200], xmm0
	movdqu XMMWORD PTR [esp+216], xmm0
	movdqu XMMWORD PTR [esp+232], xmm0
	movdqu XMMWORD PTR [esp+248], xmm0
	movdqu XMMWORD PTR [esp+264], xmm0
	movdqu XMMWORD PTR [esp+280], xmm0
	movdqu XMMWORD PTR [esp+296], xmm0
	movdqu XMMWORD PTR [esp+312], xmm0
	movdqu XMMWORD PTR [esp+328], xmm0
	movdqu XMMWORD PTR [esp+344], xmm0
	movdqu XMMWORD PTR [esp+360], xmm0
	movdqu XMMWORD PTR [esp+376], xmm0
	movdqu XMMWORD PTR [esp+392], xmm0
	movdqu XMMWORD PTR [esp+408], xmm0
	movdqu XMMWORD PTR [esp+424], xmm0
	mov DWORD PTR [esp+440], ecx
	mov DWORD PTR [esp+444], ecx
	lea esp, [esp+452]
	lea esp, [esp-460]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+456], ecx
	lea esp, [esp+460]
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

vg_blowfish_ofb_final:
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
	lea esp, [esp-112]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+116]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+120]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+124]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+128]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+48], ebx
	mov DWORD PTR [eax+52], esi
	mov DWORD PTR [eax+56], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+64], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+68], eax
	test eax, eax
	je 20f
21:
	mov esi, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+68]
	mov eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+40], eax
	mov eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+44], eax
	mov eax, edi
	mov ebx, eax
	add ebx, 40
	mov DWORD PTR [eax+32], ebx
	mov ebx, DWORD PTR [eax+32]
	mov ecx, DWORD PTR [ebx]
	bswap ecx
	mov DWORD PTR [eax+16], ecx
	mov ecx, DWORD PTR [ebx+4]
	bswap ecx
	mov DWORD PTR [eax+20], ecx
	call {vg_blowfish_encrypt_block}
	mov ecx, DWORD PTR [eax+16]
	bswap ecx
	mov DWORD PTR [eax+40], ecx
	mov ecx, DWORD PTR [eax+20]
	bswap ecx
	mov DWORD PTR [eax+44], ecx
	mov edi, eax
	mov esi, DWORD PTR [edi+64]
	mov edx, DWORD PTR [edi+68]
	cmp edx, 8
	jb 22f
	mov eax, DWORD PTR [edi+40]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [edi+44]
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+40]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+44]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub edx, 8
	mov DWORD PTR [edi+64], esi
	mov DWORD PTR [edi+68], edx
	jmp 23f
22:
	mov eax, DWORD PTR [edi+40]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [edi+44]
	mov DWORD PTR [edi+76], eax
	mov ebx, edi
	add ebx, 40
24:
	movzx eax, BYTE PTR [ebx]
	movzx ecx, BYTE PTR [esi]
	xor ecx, eax
	mov BYTE PTR [esi], cl
	add ebx, 1
	add esi, 1
	sub edx, 1
	jne 24b
	mov DWORD PTR [edi+64], esi
	mov DWORD PTR [edi+68], edx
23:
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+72]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+76]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+48]
	mov esi, DWORD PTR [edi+52]
	mov edi, DWORD PTR [edi+56]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+24], xmm0
	movdqu XMMWORD PTR [esp+40], xmm0
	movdqu XMMWORD PTR [esp+56], xmm0
	movdqu XMMWORD PTR [esp+72], xmm0
	movdqu XMMWORD PTR [esp+88], xmm0
	mov DWORD PTR [esp+104], ecx
	mov DWORD PTR [esp+108], ecx
	lea esp, [esp+112]
	lea esp, [esp-116]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	lea esp, [esp+116]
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
