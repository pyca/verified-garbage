// The functions of `src/hmac_sha384.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_sha384_init:
	mov eax, DWORD PTR [esp+16]
	cmp eax, 129
	jae 20f
	lea esp, [esp-1896]
	mov eax, DWORD PTR [esp+1900]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1904]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1908]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1912]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+272], ebx
	mov DWORD PTR [eax+276], esi
	mov DWORD PTR [eax+280], edi
	mov DWORD PTR [eax+284], ebp
	mov ebp, eax
	mov ebx, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	push ebx
	call {vg_sha384_init_core}
	pop eax
	push esi
	call {vg_sha384_init_core}
	pop eax
	mov ecx, 909522486
	mov DWORD PTR [ebx+64], ecx
	mov DWORD PTR [ebx+68], ecx
	mov DWORD PTR [ebx+72], ecx
	mov DWORD PTR [ebx+76], ecx
	mov DWORD PTR [ebx+80], ecx
	mov DWORD PTR [ebx+84], ecx
	mov DWORD PTR [ebx+88], ecx
	mov DWORD PTR [ebx+92], ecx
	mov DWORD PTR [ebx+96], ecx
	mov DWORD PTR [ebx+100], ecx
	mov DWORD PTR [ebx+104], ecx
	mov DWORD PTR [ebx+108], ecx
	mov DWORD PTR [ebx+112], ecx
	mov DWORD PTR [ebx+116], ecx
	mov DWORD PTR [ebx+120], ecx
	mov DWORD PTR [ebx+124], ecx
	mov DWORD PTR [ebx+128], ecx
	mov DWORD PTR [ebx+132], ecx
	mov DWORD PTR [ebx+136], ecx
	mov DWORD PTR [ebx+140], ecx
	mov DWORD PTR [ebx+144], ecx
	mov DWORD PTR [ebx+148], ecx
	mov DWORD PTR [ebx+152], ecx
	mov DWORD PTR [ebx+156], ecx
	mov DWORD PTR [ebx+160], ecx
	mov DWORD PTR [ebx+164], ecx
	mov DWORD PTR [ebx+168], ecx
	mov DWORD PTR [ebx+172], ecx
	mov DWORD PTR [ebx+176], ecx
	mov DWORD PTR [ebx+180], ecx
	mov DWORD PTR [ebx+184], ecx
	mov DWORD PTR [ebx+188], ecx
	mov edi, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov edx, ebx
	add edx, 64
	test ecx, ecx
	je 22f
23:
	movzx eax, BYTE PTR [edi]
	xor eax, 54
	mov BYTE PTR [edx], al
	add edi, 1
	add edx, 1
	sub ecx, 1
	jne 23b
22:
	mov eax, DWORD PTR [ebx+64]
	xor eax, 1785358954
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [ebx+68]
	xor eax, 1785358954
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [ebx+72]
	xor eax, 1785358954
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [ebx+76]
	xor eax, 1785358954
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [ebx+80]
	xor eax, 1785358954
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [ebx+84]
	xor eax, 1785358954
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [ebx+88]
	xor eax, 1785358954
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [ebx+92]
	xor eax, 1785358954
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [ebx+96]
	xor eax, 1785358954
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [ebx+100]
	xor eax, 1785358954
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [ebx+104]
	xor eax, 1785358954
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [ebx+108]
	xor eax, 1785358954
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [ebx+112]
	xor eax, 1785358954
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [ebx+116]
	xor eax, 1785358954
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [ebx+120]
	xor eax, 1785358954
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [ebx+124]
	xor eax, 1785358954
	mov DWORD PTR [esi+124], eax
	mov eax, DWORD PTR [ebx+128]
	xor eax, 1785358954
	mov DWORD PTR [esi+128], eax
	mov eax, DWORD PTR [ebx+132]
	xor eax, 1785358954
	mov DWORD PTR [esi+132], eax
	mov eax, DWORD PTR [ebx+136]
	xor eax, 1785358954
	mov DWORD PTR [esi+136], eax
	mov eax, DWORD PTR [ebx+140]
	xor eax, 1785358954
	mov DWORD PTR [esi+140], eax
	mov eax, DWORD PTR [ebx+144]
	xor eax, 1785358954
	mov DWORD PTR [esi+144], eax
	mov eax, DWORD PTR [ebx+148]
	xor eax, 1785358954
	mov DWORD PTR [esi+148], eax
	mov eax, DWORD PTR [ebx+152]
	xor eax, 1785358954
	mov DWORD PTR [esi+152], eax
	mov eax, DWORD PTR [ebx+156]
	xor eax, 1785358954
	mov DWORD PTR [esi+156], eax
	mov eax, DWORD PTR [ebx+160]
	xor eax, 1785358954
	mov DWORD PTR [esi+160], eax
	mov eax, DWORD PTR [ebx+164]
	xor eax, 1785358954
	mov DWORD PTR [esi+164], eax
	mov eax, DWORD PTR [ebx+168]
	xor eax, 1785358954
	mov DWORD PTR [esi+168], eax
	mov eax, DWORD PTR [ebx+172]
	xor eax, 1785358954
	mov DWORD PTR [esi+172], eax
	mov eax, DWORD PTR [ebx+176]
	xor eax, 1785358954
	mov DWORD PTR [esi+176], eax
	mov eax, DWORD PTR [ebx+180]
	xor eax, 1785358954
	mov DWORD PTR [esi+180], eax
	mov eax, DWORD PTR [ebx+184]
	xor eax, 1785358954
	mov DWORD PTR [esi+184], eax
	mov eax, DWORD PTR [ebx+188]
	xor eax, 1785358954
	mov DWORD PTR [esi+188], eax
	mov eax, ebx
	add eax, 64
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha512_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, esi
	mov eax, ebx
	add eax, 64
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha512_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, ebp
	mov ebx, DWORD PTR [eax+272]
	mov esi, DWORD PTR [eax+276]
	mov edi, DWORD PTR [eax+280]
	mov ebp, DWORD PTR [eax+284]
	lea esp, [esp+1896]
21:
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-3508]
	movdqu XMMWORD PTR [esp+3456], xmm0
	movdqu XMMWORD PTR [esp+3472], xmm0
	movdqu XMMWORD PTR [esp+3488], xmm0
	mov DWORD PTR [esp+3504], ecx
	mov ecx, esp
	add ecx, 3456
27:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 27b
	mov ecx, 0
	lea esp, [esp+3508]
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
	ret
20:
	lea esp, [esp-3432]
	mov eax, DWORD PTR [esp+3436]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+3440]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+3444]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+3448]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+1872], ebx
	mov DWORD PTR [eax+1876], esi
	mov DWORD PTR [eax+1880], edi
	mov DWORD PTR [eax+1884], ebp
	mov ebp, eax
	mov ecx, DWORD PTR [esp+16]
	cmp ecx, 129
	jae 24f
	mov edx, DWORD PTR [esp+12]
	jmp 25f
24:
	mov edi, ebp
	add edi, 2464
	push edi
	call {vg_sha384_init_core}
	pop eax
	mov eax, 0
	mov esi, 0
	mov ecx, DWORD PTR [esp+16]
	mov edx, DWORD PTR [esp+12]
	push ebp
	push ecx
	push edx
	push eax
	push esi
	push edi
	call {vg_sha512_update_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+16]
	mov ecx, 0
	mov edx, ebp
	add edx, 2752
	push ebp
	push edx
	push ecx
	push eax
	push edi
	call {vg_sha512_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, ebp
	add edx, 2752
	mov ecx, 48
25:
	mov edi, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	push ebp
	push ecx
	push edx
	push esi
	push edi
	call {vg_hmac_sha384_init_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, ebp
	mov ebx, DWORD PTR [eax+1872]
	mov esi, DWORD PTR [eax+1876]
	mov edi, DWORD PTR [eax+1880]
	mov ebp, DWORD PTR [eax+1884]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+3416], xmm0
	mov ecx, esp
	add ecx, 3392
26:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+24], xmm0
	movdqu XMMWORD PTR [ecx+40], xmm0
	movdqu XMMWORD PTR [ecx+56], xmm0
	movdqu XMMWORD PTR [ecx+72], xmm0
	cmp ecx, esp
	jne 26b
	mov ecx, 0
	lea esp, [esp+3432]
	jmp 21b
	.p2align 6

vg_hmac_sha384_finalize:
	lea esp, [esp-1900]
	mov eax, DWORD PTR [esp+1904]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1908]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1912]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1916]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+1920]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+272], ebx
	mov DWORD PTR [eax+276], esi
	mov DWORD PTR [eax+280], edi
	mov DWORD PTR [eax+284], ebp
	mov ebp, eax
	mov ebx, DWORD PTR [esp+4]
	mov esi, DWORD PTR [esp+8]
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esp+12]
	mov ecx, DWORD PTR [esp+16]
	mov edx, ebp
	add edx, 288
	push ebp
	push edx
	push ecx
	push eax
	push ebx
	call {vg_sha512_finalize_scratch}
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov ecx, DWORD PTR [esi]
	mov DWORD PTR [ebx], ecx
	mov ecx, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+4], ecx
	mov ecx, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+8], ecx
	mov ecx, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+12], ecx
	mov ecx, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+16], ecx
	mov ecx, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+20], ecx
	mov ecx, DWORD PTR [esi+24]
	mov DWORD PTR [ebx+24], ecx
	mov ecx, DWORD PTR [esi+28]
	mov DWORD PTR [ebx+28], ecx
	mov ecx, DWORD PTR [esi+32]
	mov DWORD PTR [ebx+32], ecx
	mov ecx, DWORD PTR [esi+36]
	mov DWORD PTR [ebx+36], ecx
	mov ecx, DWORD PTR [esi+40]
	mov DWORD PTR [ebx+40], ecx
	mov ecx, DWORD PTR [esi+44]
	mov DWORD PTR [ebx+44], ecx
	mov ecx, DWORD PTR [esi+48]
	mov DWORD PTR [ebx+48], ecx
	mov ecx, DWORD PTR [esi+52]
	mov DWORD PTR [ebx+52], ecx
	mov ecx, DWORD PTR [esi+56]
	mov DWORD PTR [ebx+56], ecx
	mov ecx, DWORD PTR [esi+60]
	mov DWORD PTR [ebx+60], ecx
	mov ecx, DWORD PTR [ebp+288]
	mov DWORD PTR [ebx+64], ecx
	mov ecx, DWORD PTR [ebp+292]
	mov DWORD PTR [ebx+68], ecx
	mov ecx, DWORD PTR [ebp+296]
	mov DWORD PTR [ebx+72], ecx
	mov ecx, DWORD PTR [ebp+300]
	mov DWORD PTR [ebx+76], ecx
	mov ecx, DWORD PTR [ebp+304]
	mov DWORD PTR [ebx+80], ecx
	mov ecx, DWORD PTR [ebp+308]
	mov DWORD PTR [ebx+84], ecx
	mov ecx, DWORD PTR [ebp+312]
	mov DWORD PTR [ebx+88], ecx
	mov ecx, DWORD PTR [ebp+316]
	mov DWORD PTR [ebx+92], ecx
	mov ecx, DWORD PTR [ebp+320]
	mov DWORD PTR [ebx+96], ecx
	mov ecx, DWORD PTR [ebp+324]
	mov DWORD PTR [ebx+100], ecx
	mov ecx, DWORD PTR [ebp+328]
	mov DWORD PTR [ebx+104], ecx
	mov ecx, DWORD PTR [ebp+332]
	mov DWORD PTR [ebx+108], ecx
	mov ecx, 128
	mov DWORD PTR [ebx+112], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+116], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+120], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+124], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+128], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+132], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+136], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+140], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+144], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+148], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+152], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+156], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+160], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+164], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+168], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+172], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+176], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+180], ecx
	mov ecx, 0
	mov DWORD PTR [ebx+184], ecx
	mov ecx, -2147155968
	mov DWORD PTR [ebx+188], ecx
	mov eax, ebx
	add eax, 64
	mov ecx, 1
	push ebp
	push ecx
	push eax
	push ebx
	call {vg_sha512_compress}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, ebx
	add eax, 64
	mov ecx, DWORD PTR [ebx+4]
	bswap ecx
	mov DWORD PTR [eax], ecx
	mov ecx, DWORD PTR [ebx]
	bswap ecx
	mov DWORD PTR [eax+4], ecx
	mov ecx, DWORD PTR [ebx+12]
	bswap ecx
	mov DWORD PTR [eax+8], ecx
	mov ecx, DWORD PTR [ebx+8]
	bswap ecx
	mov DWORD PTR [eax+12], ecx
	mov ecx, DWORD PTR [ebx+20]
	bswap ecx
	mov DWORD PTR [eax+16], ecx
	mov ecx, DWORD PTR [ebx+16]
	bswap ecx
	mov DWORD PTR [eax+20], ecx
	mov ecx, DWORD PTR [ebx+28]
	bswap ecx
	mov DWORD PTR [eax+24], ecx
	mov ecx, DWORD PTR [ebx+24]
	bswap ecx
	mov DWORD PTR [eax+28], ecx
	mov ecx, DWORD PTR [ebx+36]
	bswap ecx
	mov DWORD PTR [eax+32], ecx
	mov ecx, DWORD PTR [ebx+32]
	bswap ecx
	mov DWORD PTR [eax+36], ecx
	mov ecx, DWORD PTR [ebx+44]
	bswap ecx
	mov DWORD PTR [eax+40], ecx
	mov ecx, DWORD PTR [ebx+40]
	bswap ecx
	mov DWORD PTR [eax+44], ecx
	mov ecx, DWORD PTR [ebx+52]
	bswap ecx
	mov DWORD PTR [eax+48], ecx
	mov ecx, DWORD PTR [ebx+48]
	bswap ecx
	mov DWORD PTR [eax+52], ecx
	mov ecx, DWORD PTR [ebx+60]
	bswap ecx
	mov DWORD PTR [eax+56], ecx
	mov ecx, DWORD PTR [ebx+56]
	bswap ecx
	mov DWORD PTR [eax+60], ecx
	mov ecx, DWORD PTR [ebx+64]
	mov DWORD PTR [edi], ecx
	mov ecx, DWORD PTR [ebx+68]
	mov DWORD PTR [edi+4], ecx
	mov ecx, DWORD PTR [ebx+72]
	mov DWORD PTR [edi+8], ecx
	mov ecx, DWORD PTR [ebx+76]
	mov DWORD PTR [edi+12], ecx
	mov ecx, DWORD PTR [ebx+80]
	mov DWORD PTR [edi+16], ecx
	mov ecx, DWORD PTR [ebx+84]
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [ebx+88]
	mov DWORD PTR [edi+24], ecx
	mov ecx, DWORD PTR [ebx+92]
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [ebx+96]
	mov DWORD PTR [edi+32], ecx
	mov ecx, DWORD PTR [ebx+100]
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [ebx+104]
	mov DWORD PTR [edi+40], ecx
	mov ecx, DWORD PTR [ebx+108]
	mov DWORD PTR [edi+44], ecx
	mov eax, ebp
	mov ebx, DWORD PTR [eax+272]
	mov esi, DWORD PTR [eax+276]
	mov edi, DWORD PTR [eax+280]
	mov ebp, DWORD PTR [eax+284]
	lea esp, [esp+1900]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-1948]
	movdqu XMMWORD PTR [esp+1920], xmm0
	mov DWORD PTR [esp+1936], ecx
	mov DWORD PTR [esp+1940], ecx
	mov DWORD PTR [esp+1944], ecx
	mov ecx, esp
	add ecx, 1920
20:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx], xmm0
	movdqu XMMWORD PTR [ecx+16], xmm0
	movdqu XMMWORD PTR [ecx+32], xmm0
	movdqu XMMWORD PTR [ecx+48], xmm0
	cmp ecx, esp
	jne 20b
	mov ecx, 0
	lea esp, [esp+1948]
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
	ret
	.p2align 6
