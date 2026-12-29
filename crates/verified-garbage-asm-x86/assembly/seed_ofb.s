// The functions of `src/seed_ofb.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_ofb_aesni:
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
	lea esp, [esp-676]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+680]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+684]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+688]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+692]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+608], ebx
	mov DWORD PTR [eax+612], esi
	mov DWORD PTR [eax+616], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+644], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_SEED_AESNI}
	pop ecx
	mov DWORD PTR [edi], eax
	mov ebx, eax
	mov eax, DWORD PTR [esp+4]
	mov esi, edi
	add esi, 96
	mov ecx, 8
20:
	movdqu xmm0, XMMWORD PTR [eax]
	pshufd xmm4, xmm0, 0
	movdqu XMMWORD PTR [esi], xmm4
	pshufd xmm4, xmm0, 85
	movdqu XMMWORD PTR [esi+16], xmm4
	pshufd xmm4, xmm0, 170
	movdqu XMMWORD PTR [esi+32], xmm4
	pshufd xmm4, xmm0, 255
	movdqu XMMWORD PTR [esi+48], xmm4
	add eax, 16
	add esi, 64
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+624], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+628], eax
	test eax, eax
	je 21f
22:
	mov esi, DWORD PTR [edi+624]
	mov edx, DWORD PTR [edi+628]
	mov eax, DWORD PTR [edi+632]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [edi+636]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [edi+640]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [edi+644]
	mov DWORD PTR [edi+28], eax
	mov ebx, DWORD PTR [edi]
	movdqu xmm7, XMMWORD PTR [ebx]
	call {vg_seed_crypt1_aesni}
	mov esi, DWORD PTR [edi+624]
	mov edx, DWORD PTR [edi+628]
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+644], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+16]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+20]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+24]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+28]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 1
	mov DWORD PTR [edi+624], esi
	mov DWORD PTR [edi+628], edx
	jne 22b
21:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+632]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+636]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+640]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+644]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+608]
	mov esi, DWORD PTR [edi+612]
	mov edi, DWORD PTR [edi+616]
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
	mov DWORD PTR [esp+664], ecx
	mov DWORD PTR [esp+668], ecx
	lea esp, [esp+676]
	lea esp, [esp-680]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+676], ecx
	lea esp, [esp+680]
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

vg_seed_ofb:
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
	lea esp, [esp-1860]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1864]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1868]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1872]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1876]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+1792], ebx
	mov DWORD PTR [eax+1796], esi
	mov DWORD PTR [eax+1800], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+1828], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_SEED_SSE2}
	pop ecx
	mov DWORD PTR [edi+480], eax
	movdqu xmm0, XMMWORD PTR [eax]
	mov eax, DWORD PTR [esp+4]
	add eax, 0
	mov esi, edi
	add esi, 1280
	mov ecx, 16
20:
	movq xmm0, QWORD PTR [eax]
	pshufd xmm1, xmm0, 0
	movdqu XMMWORD PTR [esi], xmm1
	pshufd xmm1, xmm0, 85
	movdqu XMMWORD PTR [esi+16], xmm1
	add eax, 8
	add esi, 32
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+1812], eax
	test eax, eax
	je 21f
22:
	mov esi, DWORD PTR [edi+1808]
	mov edx, DWORD PTR [edi+1812]
	mov eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1024], eax
	mov eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1028], eax
	mov eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1032], eax
	mov eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1036], eax
	mov ebx, DWORD PTR [edi+480]
	mov ecx, 8
	mov esi, edi
	add esi, 1280
	call {vg_seed_crypt16_sse2}
	mov esi, DWORD PTR [edi+1808]
	mov edx, DWORD PTR [edi+1812]
	mov eax, DWORD PTR [edi+1024]
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1028]
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1032]
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1036]
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+1024]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+1028]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+1032]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+1036]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 1
	mov DWORD PTR [edi+1808], esi
	mov DWORD PTR [edi+1812], edx
	jne 22b
21:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+1816]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+1820]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+1824]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+1828]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+1792]
	mov esi, DWORD PTR [edi+1796]
	mov edi, DWORD PTR [edi+1800]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+1816], xmm0
	movdqu XMMWORD PTR [esp+1832], xmm0
	mov DWORD PTR [esp+1848], ecx
	mov DWORD PTR [esp+1852], ecx
	mov ecx, esp
	add ecx, 1792
23:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+24], xmm0
	movdqu XMMWORD PTR [ecx+40], xmm0
	movdqu XMMWORD PTR [ecx+56], xmm0
	movdqu XMMWORD PTR [ecx+72], xmm0
	cmp ecx, esp
	jne 23b
	mov ecx, 0
	lea esp, [esp+1860]
	lea esp, [esp-1868]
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
	mov DWORD PTR [esp+1864], ecx
	lea esp, [esp+1868]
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

vg_seed_ofb_final_aesni:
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
	lea esp, [esp-676]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+680]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+684]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+688]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+692]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+608], ebx
	mov DWORD PTR [eax+612], esi
	mov DWORD PTR [eax+616], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+644], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_SEED_AESNI}
	pop ecx
	mov DWORD PTR [edi], eax
	mov ebx, eax
	mov eax, DWORD PTR [esp+4]
	mov esi, edi
	add esi, 96
	mov ecx, 8
20:
	movdqu xmm0, XMMWORD PTR [eax]
	pshufd xmm4, xmm0, 0
	movdqu XMMWORD PTR [esi], xmm4
	pshufd xmm4, xmm0, 85
	movdqu XMMWORD PTR [esi+16], xmm4
	pshufd xmm4, xmm0, 170
	movdqu XMMWORD PTR [esi+32], xmm4
	pshufd xmm4, xmm0, 255
	movdqu XMMWORD PTR [esi+48], xmm4
	add eax, 16
	add esi, 64
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+624], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+628], eax
	test eax, eax
	je 21f
22:
	mov esi, DWORD PTR [edi+624]
	mov edx, DWORD PTR [edi+628]
	mov eax, DWORD PTR [edi+632]
	mov DWORD PTR [edi+16], eax
	mov eax, DWORD PTR [edi+636]
	mov DWORD PTR [edi+20], eax
	mov eax, DWORD PTR [edi+640]
	mov DWORD PTR [edi+24], eax
	mov eax, DWORD PTR [edi+644]
	mov DWORD PTR [edi+28], eax
	mov ebx, DWORD PTR [edi]
	movdqu xmm7, XMMWORD PTR [ebx]
	call {vg_seed_crypt1_aesni}
	mov esi, DWORD PTR [edi+624]
	mov edx, DWORD PTR [edi+628]
	cmp edx, 16
	jb 23f
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+644], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+16]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+20]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+24]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+28]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 16
	mov DWORD PTR [edi+624], esi
	mov DWORD PTR [edi+628], edx
	jmp 24f
23:
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+632], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+636], eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+640], eax
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+644], eax
	mov ebx, edi
	add ebx, 16
25:
	movzx eax, BYTE PTR [ebx]
	movzx ecx, BYTE PTR [esi]
	xor ecx, eax
	mov BYTE PTR [esi], cl
	add ebx, 1
	add esi, 1
	sub edx, 1
	jne 25b
	mov DWORD PTR [edi+624], esi
	mov DWORD PTR [edi+628], edx
24:
	jne 22b
21:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+632]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+636]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+640]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+644]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+608]
	mov esi, DWORD PTR [edi+612]
	mov edi, DWORD PTR [edi+616]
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
	mov DWORD PTR [esp+664], ecx
	mov DWORD PTR [esp+668], ecx
	lea esp, [esp+676]
	lea esp, [esp-680]
	test byte ptr [esp], 0
	mov ecx, 0
	mov DWORD PTR [esp], ecx
	mov DWORD PTR [esp+4], ecx
	mov DWORD PTR [esp+8], ecx
	mov DWORD PTR [esp+12], ecx
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	mov DWORD PTR [esp+676], ecx
	lea esp, [esp+680]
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

vg_seed_ofb_final:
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
	lea esp, [esp-1860]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+1864]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+1868]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+1872]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+1876]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+1792], ebx
	mov DWORD PTR [eax+1796], esi
	mov DWORD PTR [eax+1800], edi
	mov edi, eax
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [edi+1828], eax
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_SEED_SSE2}
	pop ecx
	mov DWORD PTR [edi+480], eax
	movdqu xmm0, XMMWORD PTR [eax]
	mov eax, DWORD PTR [esp+4]
	add eax, 0
	mov esi, edi
	add esi, 1280
	mov ecx, 16
20:
	movq xmm0, QWORD PTR [eax]
	pshufd xmm1, xmm0, 0
	movdqu XMMWORD PTR [esi], xmm1
	pshufd xmm1, xmm0, 85
	movdqu XMMWORD PTR [esi+16], xmm1
	add eax, 8
	add esi, 32
	sub ecx, 1
	jne 20b
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [edi+1812], eax
	test eax, eax
	je 21f
22:
	mov esi, DWORD PTR [edi+1808]
	mov edx, DWORD PTR [edi+1812]
	mov eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1024], eax
	mov eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1028], eax
	mov eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1032], eax
	mov eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1036], eax
	mov ebx, DWORD PTR [edi+480]
	mov ecx, 8
	mov esi, edi
	add esi, 1280
	call {vg_seed_crypt16_sse2}
	mov esi, DWORD PTR [edi+1808]
	mov edx, DWORD PTR [edi+1812]
	cmp edx, 16
	jb 23f
	mov eax, DWORD PTR [edi+1024]
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1028]
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1032]
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1036]
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [edi+1024]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [edi+1028]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [edi+1032]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [edi+1036]
	mov DWORD PTR [esi+12], eax
	add esi, 16
	sub edx, 16
	mov DWORD PTR [edi+1808], esi
	mov DWORD PTR [edi+1812], edx
	jmp 24f
23:
	mov eax, DWORD PTR [edi+1024]
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1028]
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1032]
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1036]
	mov DWORD PTR [edi+1828], eax
	mov ebx, edi
	add ebx, 1024
25:
	movzx eax, BYTE PTR [ebx]
	movzx ecx, BYTE PTR [esi]
	xor ecx, eax
	mov BYTE PTR [esi], cl
	add ebx, 1
	add esi, 1
	sub edx, 1
	jne 25b
	mov DWORD PTR [edi+1808], esi
	mov DWORD PTR [edi+1812], edx
24:
	jne 22b
21:
	mov esi, DWORD PTR [esp+8]
	mov eax, DWORD PTR [edi+1816]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+1820]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+1824]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+1828]
	mov DWORD PTR [esi+12], eax
	mov ebx, DWORD PTR [edi+1792]
	mov esi, DWORD PTR [edi+1796]
	mov edi, DWORD PTR [edi+1800]
	pxor xmm0, xmm0
	mov ecx, 0
	movdqu XMMWORD PTR [esp+1816], xmm0
	movdqu XMMWORD PTR [esp+1832], xmm0
	mov DWORD PTR [esp+1848], ecx
	mov DWORD PTR [esp+1852], ecx
	mov ecx, esp
	add ecx, 1792
26:
	sub ecx, 64
	movdqu XMMWORD PTR [ecx+24], xmm0
	movdqu XMMWORD PTR [ecx+40], xmm0
	movdqu XMMWORD PTR [ecx+56], xmm0
	movdqu XMMWORD PTR [ecx+72], xmm0
	cmp ecx, esp
	jne 26b
	mov ecx, 0
	lea esp, [esp+1860]
	lea esp, [esp-1868]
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
	mov DWORD PTR [esp+1864], ecx
	lea esp, [esp+1868]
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
