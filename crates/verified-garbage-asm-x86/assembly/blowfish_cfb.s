// The functions of `src/blowfish_cfb.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_cfb64_encrypt_ssse3:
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
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+16]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+20]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+412], eax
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

vg_blowfish_cfb64_encrypt:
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
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+40]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+44]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+76], eax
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

vg_blowfish_cfb64_decrypt_ssse3:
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
	lea esp, [esp-916]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+920]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+924]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+928]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+932]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+848], ebx
	mov DWORD PTR [eax+852], esi
	mov DWORD PTR [eax+856], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+864], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+868], eax
	test eax, eax
	mov eax, DWORD PTR [edi+868]
	cmp eax, 16
	jb 20f
21:
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+444], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+448], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+452], eax
	mov eax, DWORD PTR [esi+64]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+68]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+456], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+460], eax
	mov eax, DWORD PTR [esi+72]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+76]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+464], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+468], eax
	mov eax, DWORD PTR [esi+80]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+84]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+472], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+476], eax
	mov eax, DWORD PTR [esi+88]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+92]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+480], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+484], eax
	mov eax, DWORD PTR [esi+96]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+100]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+488], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+492], eax
	mov eax, DWORD PTR [esi+104]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+108]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+496], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+500], eax
	mov eax, DWORD PTR [esi+112]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+116]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+504], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+508], eax
	mov eax, DWORD PTR [esi+120]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+124]
	mov DWORD PTR [edi+876], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+416]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+420]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+424]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+428]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+432]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+436]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+440]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+444]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [esi+64]
	xor eax, DWORD PTR [edi+448]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [esi+68]
	xor eax, DWORD PTR [edi+452]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+72]
	xor eax, DWORD PTR [edi+456]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+76]
	xor eax, DWORD PTR [edi+460]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+80]
	xor eax, DWORD PTR [edi+464]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [esi+84]
	xor eax, DWORD PTR [edi+468]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [esi+88]
	xor eax, DWORD PTR [edi+472]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [esi+92]
	xor eax, DWORD PTR [edi+476]
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+96]
	xor eax, DWORD PTR [edi+480]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	xor eax, DWORD PTR [edi+484]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	xor eax, DWORD PTR [edi+488]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	xor eax, DWORD PTR [edi+492]
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [edi+496]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [edi+500]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [edi+504]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [edi+508]
	mov DWORD PTR [esi+124], eax
	add esi, 128
	sub edx, 16
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], edx
	cmp edx, 16
	jae 21b
20:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 8
	jb 22f
23:
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [esi+32]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+36]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [esi+40]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+44]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [esi+48]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+52]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+444], eax
	mov eax, DWORD PTR [esi+56]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+60]
	mov DWORD PTR [edi+876], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+416]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+420]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+424]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+428]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+432]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+436]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+440]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+444]
	mov DWORD PTR [esi+60], eax
	add esi, 64
	sub edx, 8
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], edx
	cmp edx, 8
	jae 23b
22:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 4
	jb 24f
25:
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+412], eax
	mov eax, DWORD PTR [esi+24]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+28]
	mov DWORD PTR [edi+876], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+400]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+404]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+408]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+412]
	mov DWORD PTR [esi+28], eax
	add esi, 32
	sub edx, 4
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], edx
	cmp edx, 4
	jae 25b
24:
	mov eax, DWORD PTR [edi+868]
	cmp eax, 2
	jb 26f
27:
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+876], eax
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+876], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+392]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+396]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 2
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], edx
	cmp edx, 2
	jae 27b
26:
	mov eax, DWORD PTR [edi+868]
	test eax, eax
	je 28f
29:
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+872], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+876], eax
	mov esi, DWORD PTR [esp+4]
	mov edx, esi
	add edx, 4096
	call {vg_blowfish_crypt_blocks16_ssse3}
	mov esi, DWORD PTR [edi+864]
	mov edx, DWORD PTR [edi+868]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+384]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+388]
	mov DWORD PTR [esi+4], eax
	add esi, 8
	sub edx, 1
	mov DWORD PTR [edi+864], esi
	mov DWORD PTR [edi+868], edx
	jne 29b
28:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+872]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+876]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+848]
	mov esi, DWORD PTR [edi+852]
	mov edi, DWORD PTR [edi+856]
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
	movdqu XMMWORD PTR [esp+440], xmm0
	movdqu XMMWORD PTR [esp+456], xmm0
	movdqu XMMWORD PTR [esp+472], xmm0
	movdqu XMMWORD PTR [esp+488], xmm0
	movdqu XMMWORD PTR [esp+504], xmm0
	movdqu XMMWORD PTR [esp+520], xmm0
	movdqu XMMWORD PTR [esp+536], xmm0
	movdqu XMMWORD PTR [esp+552], xmm0
	movdqu XMMWORD PTR [esp+568], xmm0
	movdqu XMMWORD PTR [esp+584], xmm0
	movdqu XMMWORD PTR [esp+600], xmm0
	movdqu XMMWORD PTR [esp+616], xmm0
	movdqu XMMWORD PTR [esp+632], xmm0
	movdqu XMMWORD PTR [esp+648], xmm0
	movdqu XMMWORD PTR [esp+664], xmm0
	movdqu XMMWORD PTR [esp+680], xmm0
	movdqu XMMWORD PTR [esp+696], xmm0
	movdqu XMMWORD PTR [esp+712], xmm0
	movdqu XMMWORD PTR [esp+728], xmm0
	movdqu XMMWORD PTR [esp+744], xmm0
	movdqu XMMWORD PTR [esp+760], xmm0
	movdqu XMMWORD PTR [esp+776], xmm0
	movdqu XMMWORD PTR [esp+792], xmm0
	movdqu XMMWORD PTR [esp+808], xmm0
	movdqu XMMWORD PTR [esp+824], xmm0
	movdqu XMMWORD PTR [esp+840], xmm0
	movdqu XMMWORD PTR [esp+856], xmm0
	movdqu XMMWORD PTR [esp+872], xmm0
	movdqu XMMWORD PTR [esp+888], xmm0
	mov DWORD PTR [esp+904], ecx
	mov DWORD PTR [esp+908], ecx
	lea esp, [esp+916]
	lea esp, [esp-924]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+920], ecx
	lea esp, [esp+924]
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

vg_blowfish_cfb64_decrypt:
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [esi+4]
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

vg_blowfish_cfb64_encrypt_final_ssse3:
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
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+16]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+20]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+412], eax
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

vg_blowfish_cfb64_encrypt_final:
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
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+40]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+44]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+76], eax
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

vg_blowfish_cfb64_decrypt_final_ssse3:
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [esi+4]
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

vg_blowfish_cfb64_decrypt_final:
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
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [esi+4]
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
