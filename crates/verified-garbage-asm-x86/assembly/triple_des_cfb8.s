// The functions of `src/triple_des_cfb8.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_cfb8_encrypt_ssse3:
	lea esp, [esp-980]
	mov eax, DWORD PTR [esp+984]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+988]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+992]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+996]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+904], ebx
	mov DWORD PTR [eax+908], esi
	mov DWORD PTR [eax+912], edi
	mov DWORD PTR [eax+916], ebp
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+932], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_TRIPLE_DES_SSSE3}
	pop ecx
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [esp+4]
	mov edx, eax
	add edx, 248
	mov esi, edi
	add esi, 48
	mov ecx, 16
20:
	mov ebp, DWORD PTR [eax]
	shr ebp, 6
	and ebp, 63
	mov ebx, ebp
	mov ebp, DWORD PTR [eax]
	shr ebp, 10
	and ebp, 16128
	or ebx, ebp
	mov ebp, DWORD PTR [eax]
	shr ebp, 14
	and ebp, 196608
	or ebx, ebp
	mov ebp, DWORD PTR [eax+4]
	ror ebp, 14
	and ebp, 3932160
	or ebx, ebp
	mov ebp, DWORD PTR [eax+4]
	ror ebp, 18
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi], ebx
	mov ebp, DWORD PTR [eax]
	shr ebp, 4
	and ebp, 16128
	mov ebx, ebp
	mov ebp, DWORD PTR [eax]
	and ebp, 63
	or ebx, ebp
	mov ebp, DWORD PTR [eax]
	shr ebp, 8
	and ebp, 4128768
	or ebx, ebp
	mov ebp, DWORD PTR [eax+4]
	ror ebp, 12
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+4], ebx
	mov ebp, DWORD PTR [edx]
	shr ebp, 6
	and ebp, 63
	mov ebx, ebp
	mov ebp, DWORD PTR [edx]
	shr ebp, 10
	and ebp, 16128
	or ebx, ebp
	mov ebp, DWORD PTR [edx]
	shr ebp, 14
	and ebp, 196608
	or ebx, ebp
	mov ebp, DWORD PTR [edx+4]
	ror ebp, 14
	and ebp, 3932160
	or ebx, ebp
	mov ebp, DWORD PTR [edx+4]
	ror ebp, 18
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+128], ebx
	mov ebp, DWORD PTR [edx]
	shr ebp, 4
	and ebp, 16128
	mov ebx, ebp
	mov ebp, DWORD PTR [edx]
	and ebp, 63
	or ebx, ebp
	mov ebp, DWORD PTR [edx]
	shr ebp, 8
	and ebp, 4128768
	or ebx, ebp
	mov ebp, DWORD PTR [edx+4]
	ror ebp, 12
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+132], ebx
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 6
	and ebp, 63
	mov ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 10
	and ebp, 16128
	or ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 14
	and ebp, 196608
	or ebx, ebp
	mov ebp, DWORD PTR [eax+260]
	ror ebp, 14
	and ebp, 3932160
	or ebx, ebp
	mov ebp, DWORD PTR [eax+260]
	ror ebp, 18
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+256], ebx
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 4
	and ebp, 16128
	mov ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	and ebp, 63
	or ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 8
	and ebp, 4128768
	or ebx, ebp
	mov ebp, DWORD PTR [eax+260]
	ror ebp, 12
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+260], ebx
	add eax, 8
	sub edx, 8
	add esi, 8
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+924], eax
	test eax, eax
	je 21f
22:
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [edi+12], eax
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+8]
	mov ecx, DWORD PTR [edi+12]
	bswap esi
	bswap ecx
	mov eax, esi
	shr eax, 4
	xor eax, ecx
	and eax, 252645135
	xor ecx, eax
	ror eax, 28
	xor esi, eax
	mov eax, esi
	shr eax, 16
	xor eax, ecx
	and eax, 65535
	xor ecx, eax
	ror eax, 16
	xor esi, eax
	mov eax, ecx
	shr eax, 2
	xor eax, esi
	and eax, 858993459
	xor esi, eax
	ror eax, 30
	xor ecx, eax
	mov eax, ecx
	shr eax, 8
	xor eax, esi
	and eax, 16711935
	xor esi, eax
	ror eax, 24
	xor ecx, eax
	mov eax, esi
	shr eax, 1
	xor eax, ecx
	and eax, 1431655765
	xor ecx, eax
	ror eax, 31
	xor esi, eax
	ror esi, 1
	ror ecx, 1
	movd xmm0, esi
	movdqu XMMWORD PTR [edi+32], xmm0
	movd xmm7, ecx
	mov ebp, edi
	add ebp, 48
	mov edx, 3
23:
	mov ecx, 8
24:
	movdqu XMMWORD PTR [edi+16], xmm7
	pshufd xmm0, xmm7, 0
	psrld xmm7, 2
	psrlq xmm0, 30
	punpckldq xmm7, xmm0
	movdqu xmm6, XMMWORD PTR [ebx]
	pand xmm7, xmm6
	movq xmm6, QWORD PTR [ebp]
	pxor xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+16]
	movdqu xmm2, XMMWORD PTR [ebx+80]
	pshufb xmm2, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+144]
	pshufb xmm3, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm7
	paddd xmm7, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm7
	pxor xmm5, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+128]
	pshufb xmm0, xmm7
	pxor xmm0, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm7
	pxor xmm2, xmm1
	movdqu xmm1, XMMWORD PTR [ebx+256]
	pshufb xmm1, xmm7
	pxor xmm1, xmm4
	paddd xmm7, xmm6
	movdqu xmm3, XMMWORD PTR [ebx+48]
	pshufb xmm3, xmm7
	pxor xmm5, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+112]
	pshufb xmm4, xmm7
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm7
	pxor xmm3, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm7
	pxor xmm4, xmm1
	paddd xmm7, xmm6
	movdqu xmm1, XMMWORD PTR [ebx+32]
	pshufb xmm1, xmm7
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm7
	pxor xmm2, xmm0
	movdqu xmm0, XMMWORD PTR [ebx+160]
	pshufb xmm0, xmm7
	pxor xmm3, xmm0
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm7
	pxor xmm4, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+288]
	pand xmm1, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+304]
	pand xmm2, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+320]
	pand xmm3, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+336]
	pand xmm4, xmm6
	pxor xmm1, xmm2
	pxor xmm3, xmm4
	pxor xmm1, xmm3
	pshufd xmm0, xmm1, 225
	pxor xmm0, xmm1
	movdqa xmm5, xmm0
	psrlq xmm5, 7
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pand xmm5, xmm6
	movdqa xmm2, xmm0
	psrlq xmm2, 15
	movdqu xmm6, XMMWORD PTR [ebx+368]
	pand xmm2, xmm6
	pxor xmm5, xmm2
	movdqa xmm4, xmm0
	psrlq xmm4, 16
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pand xmm4, xmm6
	movdqa xmm3, xmm0
	psrlq xmm3, 23
	movdqu xmm6, XMMWORD PTR [ebx+400]
	pand xmm3, xmm6
	pxor xmm4, xmm3
	pxor xmm5, xmm4
	movdqa xmm1, xmm0
	psrlq xmm1, 27
	movdqu xmm6, XMMWORD PTR [ebx+416]
	pand xmm1, xmm6
	psrlq xmm0, 30
	movdqu xmm6, XMMWORD PTR [ebx+432]
	pand xmm0, xmm6
	pxor xmm1, xmm0
	movdqu xmm7, XMMWORD PTR [edi+32]
	pxor xmm7, xmm1
	pxor xmm7, xmm5
	movdqu XMMWORD PTR [edi+32], xmm7
	pshufd xmm0, xmm7, 0
	psrld xmm7, 2
	psrlq xmm0, 30
	punpckldq xmm7, xmm0
	movdqu xmm6, XMMWORD PTR [ebx]
	pand xmm7, xmm6
	movq xmm6, QWORD PTR [ebp+8]
	pxor xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+16]
	movdqu xmm2, XMMWORD PTR [ebx+80]
	pshufb xmm2, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+144]
	pshufb xmm3, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm7
	paddd xmm7, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm7
	pxor xmm5, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+128]
	pshufb xmm0, xmm7
	pxor xmm0, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm7
	pxor xmm2, xmm1
	movdqu xmm1, XMMWORD PTR [ebx+256]
	pshufb xmm1, xmm7
	pxor xmm1, xmm4
	paddd xmm7, xmm6
	movdqu xmm3, XMMWORD PTR [ebx+48]
	pshufb xmm3, xmm7
	pxor xmm5, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+112]
	pshufb xmm4, xmm7
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm7
	pxor xmm3, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm7
	pxor xmm4, xmm1
	paddd xmm7, xmm6
	movdqu xmm1, XMMWORD PTR [ebx+32]
	pshufb xmm1, xmm7
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm7
	pxor xmm2, xmm0
	movdqu xmm0, XMMWORD PTR [ebx+160]
	pshufb xmm0, xmm7
	pxor xmm3, xmm0
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm7
	pxor xmm4, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+288]
	pand xmm1, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+304]
	pand xmm2, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+320]
	pand xmm3, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+336]
	pand xmm4, xmm6
	pxor xmm1, xmm2
	pxor xmm3, xmm4
	pxor xmm1, xmm3
	pshufd xmm0, xmm1, 225
	pxor xmm0, xmm1
	movdqa xmm5, xmm0
	psrlq xmm5, 7
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pand xmm5, xmm6
	movdqa xmm2, xmm0
	psrlq xmm2, 15
	movdqu xmm6, XMMWORD PTR [ebx+368]
	pand xmm2, xmm6
	pxor xmm5, xmm2
	movdqa xmm4, xmm0
	psrlq xmm4, 16
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pand xmm4, xmm6
	movdqa xmm3, xmm0
	psrlq xmm3, 23
	movdqu xmm6, XMMWORD PTR [ebx+400]
	pand xmm3, xmm6
	pxor xmm4, xmm3
	pxor xmm5, xmm4
	movdqa xmm1, xmm0
	psrlq xmm1, 27
	movdqu xmm6, XMMWORD PTR [ebx+416]
	pand xmm1, xmm6
	psrlq xmm0, 30
	movdqu xmm6, XMMWORD PTR [ebx+432]
	pand xmm0, xmm6
	pxor xmm1, xmm0
	movdqu xmm7, XMMWORD PTR [edi+16]
	pxor xmm7, xmm1
	pxor xmm7, xmm5
	add ebp, 16
	sub ecx, 1
	jne 24b
	movdqu xmm0, XMMWORD PTR [edi+32]
	movdqu XMMWORD PTR [edi+32], xmm7
	movdqa xmm7, xmm0
	sub edx, 1
	jne 23b
	movdqu XMMWORD PTR [edi+16], xmm7
	mov esi, DWORD PTR [edi+32]
	mov ecx, DWORD PTR [edi+16]
	ror esi, 31
	ror ecx, 31
	mov eax, esi
	shr eax, 1
	xor eax, ecx
	and eax, 1431655765
	xor ecx, eax
	ror eax, 31
	xor esi, eax
	mov eax, ecx
	shr eax, 8
	xor eax, esi
	and eax, 16711935
	xor esi, eax
	ror eax, 24
	xor ecx, eax
	mov eax, ecx
	shr eax, 2
	xor eax, esi
	and eax, 858993459
	xor esi, eax
	ror eax, 30
	xor ecx, eax
	mov eax, esi
	shr eax, 16
	xor eax, ecx
	and eax, 65535
	xor ecx, eax
	ror eax, 16
	xor esi, eax
	mov eax, esi
	shr eax, 4
	xor eax, ecx
	and eax, 252645135
	xor ecx, eax
	ror eax, 28
	xor esi, eax
	bswap esi
	bswap ecx
	mov DWORD PTR [edi+8], esi
	mov DWORD PTR [edi+12], ecx
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edi+8]
	xor eax, ecx
	mov BYTE PTR [esi], al
	movzx eax, BYTE PTR [edi+929]
	mov BYTE PTR [edi+928], al
	movzx eax, BYTE PTR [edi+930]
	mov BYTE PTR [edi+929], al
	movzx eax, BYTE PTR [edi+931]
	mov BYTE PTR [edi+930], al
	movzx eax, BYTE PTR [edi+932]
	mov BYTE PTR [edi+931], al
	movzx eax, BYTE PTR [edi+933]
	mov BYTE PTR [edi+932], al
	movzx eax, BYTE PTR [edi+934]
	mov BYTE PTR [edi+933], al
	movzx eax, BYTE PTR [edi+935]
	mov BYTE PTR [edi+934], al
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi+935], al
	add esi, 1
	sub ebp, 1
	mov DWORD PTR [edi+920], esi
	mov DWORD PTR [edi+924], ebp
	jne 22b
21:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+904]
	mov esi, DWORD PTR [edi+908]
	mov ebp, DWORD PTR [edi+916]
	mov edi, DWORD PTR [edi+912]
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
	movdqu XMMWORD PTR [esp+904], xmm0
	movdqu XMMWORD PTR [esp+920], xmm0
	movdqu XMMWORD PTR [esp+936], xmm0
	movdqu XMMWORD PTR [esp+952], xmm0
	lea esp, [esp+980]
	lea esp, [esp-996]
	mov ecx, 0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+984], ecx
	mov DWORD PTR [esp+988], ecx
	mov DWORD PTR [esp+992], ecx
	lea esp, [esp+996]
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

vg_triple_des_cfb8_encrypt:
	lea esp, [esp-968]
	mov eax, DWORD PTR [esp+972]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+976]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+980]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+984]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+904], ebx
	mov DWORD PTR [eax+908], esi
	mov DWORD PTR [eax+912], edi
	mov DWORD PTR [eax+916], ebp
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+932], eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, edi
	add edx, 520
	call {vg_triple_des_copy_schedule}
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+924], eax
	test eax, eax
	je 20f
21:
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [edi+512], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [edi+516], eax
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	mov eax, edi
	mov ecx, edi
	add ecx, 512
	mov edx, edi
	add edx, 520
	push eax
	push ecx
	push edx
	call {vg_triple_des_encrypt_block}
	pop eax
	pop eax
	pop eax
	mov DWORD PTR [edi+920], esi
	mov DWORD PTR [edi+924], ebp
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edi+512]
	xor eax, ecx
	mov BYTE PTR [esi], al
	movzx eax, BYTE PTR [edi+929]
	mov BYTE PTR [edi+928], al
	movzx eax, BYTE PTR [edi+930]
	mov BYTE PTR [edi+929], al
	movzx eax, BYTE PTR [edi+931]
	mov BYTE PTR [edi+930], al
	movzx eax, BYTE PTR [edi+932]
	mov BYTE PTR [edi+931], al
	movzx eax, BYTE PTR [edi+933]
	mov BYTE PTR [edi+932], al
	movzx eax, BYTE PTR [edi+934]
	mov BYTE PTR [edi+933], al
	movzx eax, BYTE PTR [edi+935]
	mov BYTE PTR [edi+934], al
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi+935], al
	add esi, 1
	sub ebp, 1
	mov DWORD PTR [edi+920], esi
	mov DWORD PTR [edi+924], ebp
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+904]
	mov esi, DWORD PTR [edi+908]
	mov ebp, DWORD PTR [edi+916]
	mov edi, DWORD PTR [edi+912]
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
	movdqu XMMWORD PTR [esp+904], xmm0
	movdqu XMMWORD PTR [esp+920], xmm0
	movdqu XMMWORD PTR [esp+936], xmm0
	movdqu XMMWORD PTR [esp+952], xmm0
	lea esp, [esp+968]
	lea esp, [esp-984]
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
	lea esp, [esp+984]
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

vg_triple_des_cfb8_decrypt_ssse3:
	lea esp, [esp-980]
	mov eax, DWORD PTR [esp+984]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+988]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+992]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+996]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+904], ebx
	mov DWORD PTR [eax+908], esi
	mov DWORD PTR [eax+912], edi
	mov DWORD PTR [eax+916], ebp
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+932], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_TRIPLE_DES_SSSE3}
	pop ecx
	mov DWORD PTR [edi], eax
	mov eax, DWORD PTR [esp+4]
	mov edx, eax
	add edx, 248
	mov esi, edi
	add esi, 48
	mov ecx, 16
20:
	mov ebp, DWORD PTR [eax]
	shr ebp, 6
	and ebp, 63
	mov ebx, ebp
	mov ebp, DWORD PTR [eax]
	shr ebp, 10
	and ebp, 16128
	or ebx, ebp
	mov ebp, DWORD PTR [eax]
	shr ebp, 14
	and ebp, 196608
	or ebx, ebp
	mov ebp, DWORD PTR [eax+4]
	ror ebp, 14
	and ebp, 3932160
	or ebx, ebp
	mov ebp, DWORD PTR [eax+4]
	ror ebp, 18
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi], ebx
	mov ebp, DWORD PTR [eax]
	shr ebp, 4
	and ebp, 16128
	mov ebx, ebp
	mov ebp, DWORD PTR [eax]
	and ebp, 63
	or ebx, ebp
	mov ebp, DWORD PTR [eax]
	shr ebp, 8
	and ebp, 4128768
	or ebx, ebp
	mov ebp, DWORD PTR [eax+4]
	ror ebp, 12
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+4], ebx
	mov ebp, DWORD PTR [edx]
	shr ebp, 6
	and ebp, 63
	mov ebx, ebp
	mov ebp, DWORD PTR [edx]
	shr ebp, 10
	and ebp, 16128
	or ebx, ebp
	mov ebp, DWORD PTR [edx]
	shr ebp, 14
	and ebp, 196608
	or ebx, ebp
	mov ebp, DWORD PTR [edx+4]
	ror ebp, 14
	and ebp, 3932160
	or ebx, ebp
	mov ebp, DWORD PTR [edx+4]
	ror ebp, 18
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+128], ebx
	mov ebp, DWORD PTR [edx]
	shr ebp, 4
	and ebp, 16128
	mov ebx, ebp
	mov ebp, DWORD PTR [edx]
	and ebp, 63
	or ebx, ebp
	mov ebp, DWORD PTR [edx]
	shr ebp, 8
	and ebp, 4128768
	or ebx, ebp
	mov ebp, DWORD PTR [edx+4]
	ror ebp, 12
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+132], ebx
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 6
	and ebp, 63
	mov ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 10
	and ebp, 16128
	or ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 14
	and ebp, 196608
	or ebx, ebp
	mov ebp, DWORD PTR [eax+260]
	ror ebp, 14
	and ebp, 3932160
	or ebx, ebp
	mov ebp, DWORD PTR [eax+260]
	ror ebp, 18
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+256], ebx
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 4
	and ebp, 16128
	mov ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	and ebp, 63
	or ebx, ebp
	mov ebp, DWORD PTR [eax+256]
	shr ebp, 8
	and ebp, 4128768
	or ebx, ebp
	mov ebp, DWORD PTR [eax+260]
	ror ebp, 12
	and ebp, 1056964608
	or ebx, ebp
	or ebx, 1077952576
	mov DWORD PTR [esi+260], ebx
	add eax, 8
	sub edx, 8
	add esi, 8
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+924], eax
	test eax, eax
	je 21f
22:
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [edi+8], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [edi+12], eax
	mov ebx, DWORD PTR [edi]
	mov esi, DWORD PTR [edi+8]
	mov ecx, DWORD PTR [edi+12]
	bswap esi
	bswap ecx
	mov eax, esi
	shr eax, 4
	xor eax, ecx
	and eax, 252645135
	xor ecx, eax
	ror eax, 28
	xor esi, eax
	mov eax, esi
	shr eax, 16
	xor eax, ecx
	and eax, 65535
	xor ecx, eax
	ror eax, 16
	xor esi, eax
	mov eax, ecx
	shr eax, 2
	xor eax, esi
	and eax, 858993459
	xor esi, eax
	ror eax, 30
	xor ecx, eax
	mov eax, ecx
	shr eax, 8
	xor eax, esi
	and eax, 16711935
	xor esi, eax
	ror eax, 24
	xor ecx, eax
	mov eax, esi
	shr eax, 1
	xor eax, ecx
	and eax, 1431655765
	xor ecx, eax
	ror eax, 31
	xor esi, eax
	ror esi, 1
	ror ecx, 1
	movd xmm0, esi
	movdqu XMMWORD PTR [edi+32], xmm0
	movd xmm7, ecx
	mov ebp, edi
	add ebp, 48
	mov edx, 3
23:
	mov ecx, 8
24:
	movdqu XMMWORD PTR [edi+16], xmm7
	pshufd xmm0, xmm7, 0
	psrld xmm7, 2
	psrlq xmm0, 30
	punpckldq xmm7, xmm0
	movdqu xmm6, XMMWORD PTR [ebx]
	pand xmm7, xmm6
	movq xmm6, QWORD PTR [ebp]
	pxor xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+16]
	movdqu xmm2, XMMWORD PTR [ebx+80]
	pshufb xmm2, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+144]
	pshufb xmm3, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm7
	paddd xmm7, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm7
	pxor xmm5, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+128]
	pshufb xmm0, xmm7
	pxor xmm0, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm7
	pxor xmm2, xmm1
	movdqu xmm1, XMMWORD PTR [ebx+256]
	pshufb xmm1, xmm7
	pxor xmm1, xmm4
	paddd xmm7, xmm6
	movdqu xmm3, XMMWORD PTR [ebx+48]
	pshufb xmm3, xmm7
	pxor xmm5, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+112]
	pshufb xmm4, xmm7
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm7
	pxor xmm3, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm7
	pxor xmm4, xmm1
	paddd xmm7, xmm6
	movdqu xmm1, XMMWORD PTR [ebx+32]
	pshufb xmm1, xmm7
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm7
	pxor xmm2, xmm0
	movdqu xmm0, XMMWORD PTR [ebx+160]
	pshufb xmm0, xmm7
	pxor xmm3, xmm0
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm7
	pxor xmm4, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+288]
	pand xmm1, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+304]
	pand xmm2, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+320]
	pand xmm3, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+336]
	pand xmm4, xmm6
	pxor xmm1, xmm2
	pxor xmm3, xmm4
	pxor xmm1, xmm3
	pshufd xmm0, xmm1, 225
	pxor xmm0, xmm1
	movdqa xmm5, xmm0
	psrlq xmm5, 7
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pand xmm5, xmm6
	movdqa xmm2, xmm0
	psrlq xmm2, 15
	movdqu xmm6, XMMWORD PTR [ebx+368]
	pand xmm2, xmm6
	pxor xmm5, xmm2
	movdqa xmm4, xmm0
	psrlq xmm4, 16
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pand xmm4, xmm6
	movdqa xmm3, xmm0
	psrlq xmm3, 23
	movdqu xmm6, XMMWORD PTR [ebx+400]
	pand xmm3, xmm6
	pxor xmm4, xmm3
	pxor xmm5, xmm4
	movdqa xmm1, xmm0
	psrlq xmm1, 27
	movdqu xmm6, XMMWORD PTR [ebx+416]
	pand xmm1, xmm6
	psrlq xmm0, 30
	movdqu xmm6, XMMWORD PTR [ebx+432]
	pand xmm0, xmm6
	pxor xmm1, xmm0
	movdqu xmm7, XMMWORD PTR [edi+32]
	pxor xmm7, xmm1
	pxor xmm7, xmm5
	movdqu XMMWORD PTR [edi+32], xmm7
	pshufd xmm0, xmm7, 0
	psrld xmm7, 2
	psrlq xmm0, 30
	punpckldq xmm7, xmm0
	movdqu xmm6, XMMWORD PTR [ebx]
	pand xmm7, xmm6
	movq xmm6, QWORD PTR [ebp+8]
	pxor xmm7, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+16]
	movdqu xmm2, XMMWORD PTR [ebx+80]
	pshufb xmm2, xmm7
	movdqu xmm3, XMMWORD PTR [ebx+144]
	pshufb xmm3, xmm7
	movdqu xmm1, XMMWORD PTR [ebx+208]
	pshufb xmm1, xmm7
	movdqu xmm4, XMMWORD PTR [ebx+272]
	pshufb xmm4, xmm7
	paddd xmm7, xmm6
	movdqu xmm5, XMMWORD PTR [ebx+64]
	pshufb xmm5, xmm7
	pxor xmm5, xmm2
	movdqu xmm0, XMMWORD PTR [ebx+128]
	pshufb xmm0, xmm7
	pxor xmm0, xmm3
	movdqu xmm2, XMMWORD PTR [ebx+192]
	pshufb xmm2, xmm7
	pxor xmm2, xmm1
	movdqu xmm1, XMMWORD PTR [ebx+256]
	pshufb xmm1, xmm7
	pxor xmm1, xmm4
	paddd xmm7, xmm6
	movdqu xmm3, XMMWORD PTR [ebx+48]
	pshufb xmm3, xmm7
	pxor xmm5, xmm3
	movdqu xmm4, XMMWORD PTR [ebx+112]
	pshufb xmm4, xmm7
	pxor xmm0, xmm4
	movdqu xmm3, XMMWORD PTR [ebx+176]
	pshufb xmm3, xmm7
	pxor xmm3, xmm2
	movdqu xmm4, XMMWORD PTR [ebx+240]
	pshufb xmm4, xmm7
	pxor xmm4, xmm1
	paddd xmm7, xmm6
	movdqu xmm1, XMMWORD PTR [ebx+32]
	pshufb xmm1, xmm7
	pxor xmm1, xmm5
	movdqu xmm2, XMMWORD PTR [ebx+96]
	pshufb xmm2, xmm7
	pxor xmm2, xmm0
	movdqu xmm0, XMMWORD PTR [ebx+160]
	pshufb xmm0, xmm7
	pxor xmm3, xmm0
	movdqu xmm5, XMMWORD PTR [ebx+224]
	pshufb xmm5, xmm7
	pxor xmm4, xmm5
	movdqu xmm6, XMMWORD PTR [ebx+288]
	pand xmm1, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+304]
	pand xmm2, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+320]
	pand xmm3, xmm6
	movdqu xmm6, XMMWORD PTR [ebx+336]
	pand xmm4, xmm6
	pxor xmm1, xmm2
	pxor xmm3, xmm4
	pxor xmm1, xmm3
	pshufd xmm0, xmm1, 225
	pxor xmm0, xmm1
	movdqa xmm5, xmm0
	psrlq xmm5, 7
	movdqu xmm6, XMMWORD PTR [ebx+352]
	pand xmm5, xmm6
	movdqa xmm2, xmm0
	psrlq xmm2, 15
	movdqu xmm6, XMMWORD PTR [ebx+368]
	pand xmm2, xmm6
	pxor xmm5, xmm2
	movdqa xmm4, xmm0
	psrlq xmm4, 16
	movdqu xmm6, XMMWORD PTR [ebx+384]
	pand xmm4, xmm6
	movdqa xmm3, xmm0
	psrlq xmm3, 23
	movdqu xmm6, XMMWORD PTR [ebx+400]
	pand xmm3, xmm6
	pxor xmm4, xmm3
	pxor xmm5, xmm4
	movdqa xmm1, xmm0
	psrlq xmm1, 27
	movdqu xmm6, XMMWORD PTR [ebx+416]
	pand xmm1, xmm6
	psrlq xmm0, 30
	movdqu xmm6, XMMWORD PTR [ebx+432]
	pand xmm0, xmm6
	pxor xmm1, xmm0
	movdqu xmm7, XMMWORD PTR [edi+16]
	pxor xmm7, xmm1
	pxor xmm7, xmm5
	add ebp, 16
	sub ecx, 1
	jne 24b
	movdqu xmm0, XMMWORD PTR [edi+32]
	movdqu XMMWORD PTR [edi+32], xmm7
	movdqa xmm7, xmm0
	sub edx, 1
	jne 23b
	movdqu XMMWORD PTR [edi+16], xmm7
	mov esi, DWORD PTR [edi+32]
	mov ecx, DWORD PTR [edi+16]
	ror esi, 31
	ror ecx, 31
	mov eax, esi
	shr eax, 1
	xor eax, ecx
	and eax, 1431655765
	xor ecx, eax
	ror eax, 31
	xor esi, eax
	mov eax, ecx
	shr eax, 8
	xor eax, esi
	and eax, 16711935
	xor esi, eax
	ror eax, 24
	xor ecx, eax
	mov eax, ecx
	shr eax, 2
	xor eax, esi
	and eax, 858993459
	xor esi, eax
	ror eax, 30
	xor ecx, eax
	mov eax, esi
	shr eax, 16
	xor eax, ecx
	and eax, 65535
	xor ecx, eax
	ror eax, 16
	xor esi, eax
	mov eax, esi
	shr eax, 4
	xor eax, ecx
	and eax, 252645135
	xor ecx, eax
	ror eax, 28
	xor esi, eax
	bswap esi
	bswap ecx
	mov DWORD PTR [edi+8], esi
	mov DWORD PTR [edi+12], ecx
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	movzx eax, BYTE PTR [edi+929]
	mov BYTE PTR [edi+928], al
	movzx eax, BYTE PTR [edi+930]
	mov BYTE PTR [edi+929], al
	movzx eax, BYTE PTR [edi+931]
	mov BYTE PTR [edi+930], al
	movzx eax, BYTE PTR [edi+932]
	mov BYTE PTR [edi+931], al
	movzx eax, BYTE PTR [edi+933]
	mov BYTE PTR [edi+932], al
	movzx eax, BYTE PTR [edi+934]
	mov BYTE PTR [edi+933], al
	movzx eax, BYTE PTR [edi+935]
	mov BYTE PTR [edi+934], al
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi+935], al
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edi+8]
	xor eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	sub ebp, 1
	mov DWORD PTR [edi+920], esi
	mov DWORD PTR [edi+924], ebp
	jne 22b
21:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+904]
	mov esi, DWORD PTR [edi+908]
	mov ebp, DWORD PTR [edi+916]
	mov edi, DWORD PTR [edi+912]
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
	movdqu XMMWORD PTR [esp+904], xmm0
	movdqu XMMWORD PTR [esp+920], xmm0
	movdqu XMMWORD PTR [esp+936], xmm0
	movdqu XMMWORD PTR [esp+952], xmm0
	lea esp, [esp+980]
	lea esp, [esp-996]
	mov ecx, 0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+28], ecx
	mov DWORD PTR [esp+32], ecx
	mov DWORD PTR [esp+36], ecx
	mov DWORD PTR [esp+984], ecx
	mov DWORD PTR [esp+988], ecx
	mov DWORD PTR [esp+992], ecx
	lea esp, [esp+996]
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

vg_triple_des_cfb8_decrypt:
	lea esp, [esp-968]
	mov eax, DWORD PTR [esp+972]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+976]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+980]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+984]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+904], ebx
	mov DWORD PTR [eax+908], esi
	mov DWORD PTR [eax+912], edi
	mov DWORD PTR [eax+916], ebp
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+928], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+932], eax
	mov ecx, DWORD PTR [esp+4]
	mov edx, edi
	add edx, 520
	call {vg_triple_des_copy_schedule}
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+920], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+924], eax
	test eax, eax
	je 20f
21:
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [edi+512], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [edi+516], eax
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	mov eax, edi
	mov ecx, edi
	add ecx, 512
	mov edx, edi
	add edx, 520
	push eax
	push ecx
	push edx
	call {vg_triple_des_encrypt_block}
	pop eax
	pop eax
	pop eax
	mov DWORD PTR [edi+920], esi
	mov DWORD PTR [edi+924], ebp
	mov esi, DWORD PTR [edi+920]
	mov ebp, DWORD PTR [edi+924]
	movzx eax, BYTE PTR [edi+929]
	mov BYTE PTR [edi+928], al
	movzx eax, BYTE PTR [edi+930]
	mov BYTE PTR [edi+929], al
	movzx eax, BYTE PTR [edi+931]
	mov BYTE PTR [edi+930], al
	movzx eax, BYTE PTR [edi+932]
	mov BYTE PTR [edi+931], al
	movzx eax, BYTE PTR [edi+933]
	mov BYTE PTR [edi+932], al
	movzx eax, BYTE PTR [edi+934]
	mov BYTE PTR [edi+933], al
	movzx eax, BYTE PTR [edi+935]
	mov BYTE PTR [edi+934], al
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi+935], al
	movzx eax, BYTE PTR [esi]
	movzx ecx, BYTE PTR [edi+512]
	xor eax, ecx
	mov BYTE PTR [esi], al
	add esi, 1
	sub ebp, 1
	mov DWORD PTR [edi+920], esi
	mov DWORD PTR [edi+924], ebp
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+928]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+932]
	mov DWORD PTR [esi+4], eax
	mov ebx, DWORD PTR [edi+904]
	mov esi, DWORD PTR [edi+908]
	mov ebp, DWORD PTR [edi+916]
	mov edi, DWORD PTR [edi+912]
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
	movdqu XMMWORD PTR [esp+904], xmm0
	movdqu XMMWORD PTR [esp+920], xmm0
	movdqu XMMWORD PTR [esp+936], xmm0
	movdqu XMMWORD PTR [esp+952], xmm0
	lea esp, [esp+968]
	lea esp, [esp-984]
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
	lea esp, [esp+984]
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
