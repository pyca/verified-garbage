// The functions of `src/sm4_ctr.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_ctr_aesni:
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
	lea esp, [esp-756]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+760]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+764]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+768]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+772]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+688], ebx
	mov DWORD PTR [eax+692], esi
	mov DWORD PTR [eax+696], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+712], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+724], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_SM4_AESNI_WIDE}
	pop ecx
	mov DWORD PTR [edi], eax
	mov ebx, eax
	mov eax, DWORD PTR [esp+4]
	mov esi, edi
	add esi, 96
	mov ecx, 8
	movdqu xmm7, XMMWORD PTR [ebx]
20:
	movdqu xmm0, XMMWORD PTR [eax]
	movdqu xmm1, XMMWORD PTR [ebx+224]
	pshufb xmm0, xmm1
	movdqa xmm1, xmm0
	psrld xmm1, 4
	pand xmm1, xmm7
	pand xmm0, xmm7
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm0
	movdqu xmm3, XMMWORD PTR [ebx+208]
	pshufb xmm3, xmm1
	pxor xmm2, xmm3
	pshufd xmm3, xmm2, 0
	movdqu XMMWORD PTR [esi], xmm3
	pshufd xmm3, xmm2, 85
	movdqu XMMWORD PTR [esi+16], xmm3
	pshufd xmm3, xmm2, 170
	movdqu XMMWORD PTR [esi+32], xmm3
	pshufd xmm3, xmm2, 255
	movdqu XMMWORD PTR [esi+48], xmm3
	add eax, 16
	add esi, 64
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+704], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+708], eax
	test eax, eax
	mov eax, DWORD PTR [edi+708]
	cmp eax, 4
	jb 21f
22:
	mov esi, DWORD PTR [edi+704]
	mov edx, DWORD PTR [edi+708]
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+624], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+628], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+644], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+648], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+652], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+656], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+660], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+664], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+668], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+672], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+676], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+680], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+684], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	call {vg_sm4_crypt4_aesni}
	mov esi, DWORD PTR [edi+704]
	mov edx, DWORD PTR [edi+708]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+624]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+628]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+632]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+636]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+640]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+644]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+648]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+652]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+656]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+660]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+664]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+668]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+672]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+676]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+680]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+684]
	mov DWORD PTR [esi+60], eax
	add esi, 64
	sub edx, 4
	mov DWORD PTR [edi+704], esi
	mov DWORD PTR [edi+708], edx
	cmp edx, 4
	jae 22b
21:
	mov eax, DWORD PTR [edi+708]
	cmp eax, 2
	jb 23f
24:
	mov esi, DWORD PTR [edi+704]
	mov edx, DWORD PTR [edi+708]
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+624], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+628], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+644], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+648], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+652], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	call {vg_sm4_crypt4_aesni}
	mov esi, DWORD PTR [edi+704]
	mov edx, DWORD PTR [edi+708]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+624]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+628]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+632]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+636]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+640]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+644]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+648]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+652]
	mov DWORD PTR [esi+28], eax
	add esi, 32
	sub edx, 2
	mov DWORD PTR [edi+704], esi
	mov DWORD PTR [edi+708], edx
	cmp edx, 2
	jae 24b
23:
	mov eax, DWORD PTR [edi+708]
	test eax, eax
	je 25f
26:
	mov esi, DWORD PTR [edi+704]
	mov edx, DWORD PTR [edi+708]
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [edi+624], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [edi+628], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+724]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+724], eax
	mov eax, DWORD PTR [edi+720]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+720], eax
	mov eax, DWORD PTR [edi+716]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+716], eax
	mov eax, DWORD PTR [edi+712]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+712], eax
	call {vg_sm4_crypt4_aesni}
	mov esi, DWORD PTR [edi+704]
	mov edx, DWORD PTR [edi+708]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+624]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+628]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+632]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+636]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 1
	mov DWORD PTR [edi+704], esi
	mov DWORD PTR [edi+708], edx
	jne 26b
25:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+712]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+716]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+720]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+724]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+688]
	mov esi, DWORD PTR [edi+692]
	mov edi, DWORD PTR [edi+696]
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
	mov DWORD PTR [esp+744], ecx
	mov DWORD PTR [esp+748], ecx
	lea esp, [esp+756]
	lea esp, [esp-760]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+756], ecx
	lea esp, [esp+760]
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

vg_sm4_ctr:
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
	lea esp, [esp-1496]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1500]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1504]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1508]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1512]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+1432], ebx
	mov DWORD PTR [eax+1436], esi
	mov DWORD PTR [eax+1440], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+1468], eax
	mov eax, 179
	mov edx, 0
	mov ecx, DWORD PTR [esp+4]
	push eax
	push edi
	push edx
	push ecx
	call {vg_sm4_prepare_keys}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+20]
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+1448], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+1452], eax
	test eax, eax
	mov eax, DWORD PTR [edi+1452]
	cmp eax, 8
	jb 20f
21:
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+276], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+284], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+288], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+292], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+296], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+300], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+304], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+308], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+312], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+316], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+348], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+380], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebx, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebx
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+272]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+276]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+280]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+284]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+288]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+292]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+296]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+300]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+304]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+308]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+312]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+316]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [esi+64]
	xor eax, DWORD PTR [edi+320]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [esi+68]
	xor eax, DWORD PTR [edi+324]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+72]
	xor eax, DWORD PTR [edi+328]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [esi+76]
	xor eax, DWORD PTR [edi+332]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [esi+80]
	xor eax, DWORD PTR [edi+336]
	mov DWORD PTR [esi+80], eax
	mov eax, DWORD PTR [esi+84]
	xor eax, DWORD PTR [edi+340]
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [esi+88]
	xor eax, DWORD PTR [edi+344]
	mov DWORD PTR [esi+88], eax
	mov eax, DWORD PTR [esi+92]
	xor eax, DWORD PTR [edi+348]
	mov DWORD PTR [esi+92], eax
	mov eax, DWORD PTR [esi+96]
	xor eax, DWORD PTR [edi+352]
	mov DWORD PTR [esi+96], eax
	mov eax, DWORD PTR [esi+100]
	xor eax, DWORD PTR [edi+356]
	mov DWORD PTR [esi+100], eax
	mov eax, DWORD PTR [esi+104]
	xor eax, DWORD PTR [edi+360]
	mov DWORD PTR [esi+104], eax
	mov eax, DWORD PTR [esi+108]
	xor eax, DWORD PTR [edi+364]
	mov DWORD PTR [esi+108], eax
	mov eax, DWORD PTR [esi+112]
	xor eax, DWORD PTR [edi+368]
	mov DWORD PTR [esi+112], eax
	mov eax, DWORD PTR [esi+116]
	xor eax, DWORD PTR [edi+372]
	mov DWORD PTR [esi+116], eax
	mov eax, DWORD PTR [esi+120]
	xor eax, DWORD PTR [edi+376]
	mov DWORD PTR [esi+120], eax
	mov eax, DWORD PTR [esi+124]
	xor eax, DWORD PTR [edi+380]
	mov DWORD PTR [esi+124], eax
	add esi, 128
	sub edx, 8
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], edx
	cmp edx, 8
	jae 21b
20:
	mov eax, DWORD PTR [edi+1452]
	cmp eax, 4
	jb 22f
23:
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+276], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+284], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+288], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+292], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+296], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+300], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+304], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+308], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+312], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+316], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebx, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebx
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+272]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+276]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+280]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+284]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [edi+288]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [edi+292]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [edi+296]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [edi+300]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [edi+304]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [edi+308]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [edi+312]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [edi+316]
	mov DWORD PTR [esi+60], eax
	add esi, 64
	sub edx, 4
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], edx
	cmp edx, 4
	jae 23b
22:
	mov eax, DWORD PTR [edi+1452]
	cmp eax, 2
	jb 24f
25:
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+276], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+280], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+284], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebx, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebx
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [edi+272]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [edi+276]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [edi+280]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [edi+284]
	mov DWORD PTR [esi+28], eax
	add esi, 32
	sub edx, 2
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], edx
	cmp edx, 2
	jae 25b
24:
	mov eax, DWORD PTR [edi+1452]
	test eax, eax
	je 26f
27:
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+1468]
	bswap eax
	add eax, 1
	bswap eax
	mov DWORD PTR [edi+1468], eax
	mov eax, DWORD PTR [edi+1464]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1464], eax
	mov eax, DWORD PTR [edi+1460]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1460], eax
	mov eax, DWORD PTR [edi+1456]
	bswap eax
	adc eax, 0
	bswap eax
	mov DWORD PTR [edi+1456], eax
	mov esi, DWORD PTR [edi+1448]
	mov ebx, DWORD PTR [edi+1452]
	mov eax, 179
	push eax
	push edi
	call {vg_sm4_crypt_prepared}
	pop eax
	pop eax
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], ebx
	mov esi, DWORD PTR [edi+1448]
	mov edx, DWORD PTR [edi+1452]
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+256]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+260]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+264]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+268]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 1
	mov DWORD PTR [edi+1448], esi
	mov DWORD PTR [edi+1452], edx
	jne 27b
26:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+1456]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+1460]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+1464]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+1468]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+1432]
	mov esi, DWORD PTR [edi+1436]
	mov edi, DWORD PTR [edi+1440]
	pxor xmm0, xmm0
	mov ecx, 0
	mov ecx, esp
	add ecx, 1472
28:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+24], xmm0
	movdqu XMMWORD PTR [ecx+40], xmm0
	movdqu XMMWORD PTR [ecx+56], xmm0
	movdqu XMMWORD PTR [ecx+72], xmm0
	cmp ecx, esp
	jne 28b
	mov ecx, 0
	lea esp, [esp+1496]
	lea esp, [esp-1516]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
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
	lea esp, [esp+1516]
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

vg_sm4_ctr_final_aesni:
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
	lea esp, [esp-56]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	shr esi, 4
	push esi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+16]
	and eax, 15
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esp+20]
	mov ecx, 0
	mov DWORD PTR [eax+16], ecx
	mov DWORD PTR [eax+20], ecx
	mov DWORD PTR [eax+24], ecx
	mov DWORD PTR [eax+28], ecx
	mov ebx, eax
	add ebx, 16
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov esi, 1
	push esi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr_aesni}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+20]
	add ebx, 16
	mov esi, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+16]
	mov eax, edx
	and edx, 15
	sub eax, edx
	add esi, eax
21:
	movzx eax, BYTE PTR [ebx]
	movzx ecx, BYTE PTR [esi]
	xor ecx, eax
	mov BYTE PTR [esi], cl
	add ebx, 1
	add esi, 1
	sub edx, 1
	jne 21b
20:
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax]
	mov esi, DWORD PTR [eax+4]
	mov edi, DWORD PTR [eax+8]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+24], xmm0
	movdqu XMMWORD PTR [esp+40], xmm0
	lea esp, [esp+56]
	lea esp, [esp-1624]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp+1516], ecx
	mov DWORD PTR [esp+1536], ecx
	mov DWORD PTR [esp+1540], ecx
	mov DWORD PTR [esp+1544], ecx
	mov DWORD PTR [esp+1548], ecx
	mov DWORD PTR [esp+1552], ecx
	mov DWORD PTR [esp+1556], ecx
	mov DWORD PTR [esp+1560], ecx
	mov DWORD PTR [esp+1564], ecx
	mov DWORD PTR [esp+1568], ecx
	mov DWORD PTR [esp+1572], ecx
	mov DWORD PTR [esp+1576], ecx
	mov DWORD PTR [esp+1580], ecx
	mov DWORD PTR [esp+1584], ecx
	mov DWORD PTR [esp+1588], ecx
	lea esp, [esp+1624]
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

vg_sm4_ctr_final:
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
	lea esp, [esp-56]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+60]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+64]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+68]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+72]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov ebx, DWORD PTR [esp+12]
	mov esi, DWORD PTR [esp+16]
	shr esi, 4
	push esi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+16]
	and eax, 15
	test eax, eax
	je 20f
	mov eax, DWORD PTR [esp+20]
	mov ecx, 0
	mov DWORD PTR [eax+16], ecx
	mov DWORD PTR [eax+20], ecx
	mov DWORD PTR [eax+24], ecx
	mov DWORD PTR [eax+28], ecx
	mov ebx, eax
	add ebx, 16
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+8]
	mov esi, 1
	push esi
	push ebx
	push edx
	push eax
	call {vg_sm4_ctr}
	pop eax
	pop eax
	pop eax
	pop eax
	mov ebx, DWORD PTR [esp+20]
	add ebx, 16
	mov esi, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+16]
	mov eax, edx
	and edx, 15
	sub eax, edx
	add esi, eax
21:
	movzx eax, BYTE PTR [ebx]
	movzx ecx, BYTE PTR [esi]
	xor ecx, eax
	mov BYTE PTR [esi], cl
	add ebx, 1
	add esi, 1
	sub edx, 1
	jne 21b
20:
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax]
	mov esi, DWORD PTR [eax+4]
	mov edi, DWORD PTR [eax+8]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+24], xmm0
	movdqu XMMWORD PTR [esp+40], xmm0
	lea esp, [esp+56]
	lea esp, [esp-1624]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp+1516], ecx
	mov DWORD PTR [esp+1536], ecx
	mov DWORD PTR [esp+1540], ecx
	mov DWORD PTR [esp+1544], ecx
	mov DWORD PTR [esp+1548], ecx
	mov DWORD PTR [esp+1552], ecx
	mov DWORD PTR [esp+1556], ecx
	mov DWORD PTR [esp+1560], ecx
	mov DWORD PTR [esp+1564], ecx
	mov DWORD PTR [esp+1568], ecx
	mov DWORD PTR [esp+1572], ecx
	mov DWORD PTR [esp+1576], ecx
	mov DWORD PTR [esp+1580], ecx
	mov DWORD PTR [esp+1584], ecx
	mov DWORD PTR [esp+1588], ecx
	lea esp, [esp+1624]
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
