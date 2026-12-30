// The functions of `src/internal/vg_blake2b_compress.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blake2b_compress:
	mov eax, DWORD PTR [esp+28]
	mov DWORD PTR [eax+292], esi
	mov DWORD PTR [eax+296], edi
	mov esi, eax
	mov eax, DWORD PTR [esp+8]
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [esi+264], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [esi+268], eax
	mov eax, 0
	mov DWORD PTR [esi+272], eax
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esp+24]
	mov ecx, 0
	cmp ecx, eax
	sbb ecx, ecx
	mov DWORD PTR [esi+280], ecx
	mov DWORD PTR [esi+284], ecx
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [esi+260], eax
	test eax, eax
	je 20f
	mov eax, -205731576
	mov DWORD PTR [esi+128], eax
	mov eax, 1779033703
	mov DWORD PTR [esi+132], eax
	mov eax, -2067093701
	mov DWORD PTR [esi+136], eax
	mov eax, -1150833019
	mov DWORD PTR [esi+140], eax
	mov eax, -23791573
	mov DWORD PTR [esi+144], eax
	mov eax, 1013904242
	mov DWORD PTR [esi+148], eax
	mov eax, 1595750129
	mov DWORD PTR [esi+152], eax
	mov eax, -1521486534
	mov DWORD PTR [esi+156], eax
	mov eax, -1377402159
	mov DWORD PTR [esi+160], eax
	mov eax, 1359893119
	mov DWORD PTR [esi+164], eax
	mov eax, 725511199
	mov DWORD PTR [esi+168], eax
	mov eax, -1694144372
	mov DWORD PTR [esi+172], eax
	mov eax, -79577749
	mov DWORD PTR [esi+176], eax
	mov eax, 528734635
	mov DWORD PTR [esi+180], eax
	mov eax, 327033209
	mov DWORD PTR [esi+184], eax
	mov eax, 1541459225
	mov DWORD PTR [esi+188], eax
21:
	mov edi, DWORD PTR [esi+256]
	mov ecx, DWORD PTR [esp+4]
	movdqu xmm3, XMMWORD PTR [esi+176]
	movq xmm5, QWORD PTR [esi+280]
	pxor xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqu xmm1, XMMWORD PTR [ecx+48]
	movdqu XMMWORD PTR [esi], xmm1
	movdqu xmm3, XMMWORD PTR [esi+160]
	movdqu xmm5, XMMWORD PTR [esi+264]
	pxor xmm3, xmm5
	movdqu xmm2, XMMWORD PTR [esi+128]
	movdqu xmm7, XMMWORD PTR [esi+144]
	movdqu xmm0, XMMWORD PTR [ecx]
	movdqu xmm6, XMMWORD PTR [ecx+16]
	movdqu xmm1, XMMWORD PTR [ecx+32]
	mov edx, 2
22:
	movq xmm4, QWORD PTR [edi]
	movq xmm5, QWORD PTR [edi+16]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+8]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+32]
	movq xmm5, QWORD PTR [edi+48]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+40]
	movq xmm5, QWORD PTR [edi+56]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+64]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+72]
	movq xmm5, QWORD PTR [edi+88]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+112]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+104]
	movq xmm5, QWORD PTR [edi+120]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+112]
	movq xmm5, QWORD PTR [edi+32]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+80]
	movq xmm5, QWORD PTR [edi+64]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+72]
	movq xmm5, QWORD PTR [edi+104]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+120]
	movq xmm5, QWORD PTR [edi+48]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+8]
	movq xmm5, QWORD PTR [edi]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+16]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+88]
	movq xmm5, QWORD PTR [edi+40]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+56]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	sub edx, 1
	je 23f
	movq xmm4, QWORD PTR [edi+88]
	movq xmm5, QWORD PTR [edi+96]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+64]
	movq xmm5, QWORD PTR [edi]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+40]
	movq xmm5, QWORD PTR [edi+120]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+104]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+80]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+112]
	movq xmm5, QWORD PTR [edi+48]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+56]
	movq xmm5, QWORD PTR [edi+72]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+8]
	movq xmm5, QWORD PTR [edi+32]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+56]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+72]
	movq xmm5, QWORD PTR [edi+8]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+104]
	movq xmm5, QWORD PTR [edi+88]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+112]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+40]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+48]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+32]
	movq xmm5, QWORD PTR [edi+120]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi]
	movq xmm5, QWORD PTR [edi+64]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+72]
	movq xmm5, QWORD PTR [edi+40]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi]
	movq xmm5, QWORD PTR [edi+56]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+32]
	movq xmm5, QWORD PTR [edi+120]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+112]
	movq xmm5, QWORD PTR [edi+88]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+8]
	movq xmm5, QWORD PTR [edi+96]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+48]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+64]
	movq xmm5, QWORD PTR [edi+104]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+48]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi]
	movq xmm5, QWORD PTR [edi+64]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+88]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+32]
	movq xmm5, QWORD PTR [edi+56]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+104]
	movq xmm5, QWORD PTR [edi+40]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+120]
	movq xmm5, QWORD PTR [edi+8]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+112]
	movq xmm5, QWORD PTR [edi+72]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+8]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+40]
	movq xmm5, QWORD PTR [edi+120]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+112]
	movq xmm5, QWORD PTR [edi+32]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+104]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi]
	movq xmm5, QWORD PTR [edi+48]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+56]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+72]
	movq xmm5, QWORD PTR [edi+64]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+88]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+104]
	movq xmm5, QWORD PTR [edi+56]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+88]
	movq xmm5, QWORD PTR [edi+112]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+24]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+8]
	movq xmm5, QWORD PTR [edi+72]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+40]
	movq xmm5, QWORD PTR [edi+120]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi]
	movq xmm5, QWORD PTR [edi+32]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+64]
	movq xmm5, QWORD PTR [edi+16]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+48]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+48]
	movq xmm5, QWORD PTR [edi+112]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+120]
	movq xmm5, QWORD PTR [edi+72]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+88]
	movq xmm5, QWORD PTR [edi]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+24]
	movq xmm5, QWORD PTR [edi+64]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi+104]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+56]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+8]
	movq xmm5, QWORD PTR [edi+80]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+32]
	movq xmm5, QWORD PTR [edi+40]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
	movq xmm4, QWORD PTR [edi+80]
	movq xmm5, QWORD PTR [edi+64]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+16]
	movq xmm5, QWORD PTR [edi+32]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+56]
	movq xmm5, QWORD PTR [edi+8]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+48]
	movq xmm5, QWORD PTR [edi+40]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm4
	movq xmm4, QWORD PTR [edi+120]
	movq xmm5, QWORD PTR [edi+72]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm1
	paddq xmm0, xmm4
	pxor xmm3, xmm0
	pshufd xmm3, xmm3, 177
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+88]
	movq xmm5, QWORD PTR [edi+112]
	punpcklqdq xmm4, xmm5
	paddq xmm0, xmm4
	paddq xmm0, xmm1
	pxor xmm3, xmm0
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm7, xmm3
	pxor xmm1, xmm7
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	movdqu XMMWORD PTR [esi], xmm1
	movdqa xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi+16]
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm5
	movq xmm4, QWORD PTR [edi+24]
	movq xmm5, QWORD PTR [edi+104]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm1
	paddq xmm6, xmm4
	pxor xmm3, xmm6
	pshufd xmm3, xmm3, 177
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 24
	psllq xmm5, 40
	pxor xmm1, xmm5
	movq xmm4, QWORD PTR [edi+96]
	movq xmm5, QWORD PTR [edi]
	punpcklqdq xmm4, xmm5
	paddq xmm6, xmm4
	paddq xmm6, xmm1
	pxor xmm3, xmm6
	pshuflw xmm3, xmm3, 57
	pshufhw xmm3, xmm3, 57
	paddq xmm2, xmm3
	pxor xmm1, xmm2
	movdqa xmm5, xmm1
	psrlq xmm1, 63
	paddq xmm5, xmm5
	pxor xmm1, xmm5
	movdqu xmm5, XMMWORD PTR [esi]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm1
	punpckhqdq xmm1, xmm5
	movdqu XMMWORD PTR [esi], xmm4
	movdqu xmm5, XMMWORD PTR [esi+16]
	pshufd xmm5, xmm5, 78
	movdqa xmm4, xmm5
	punpcklqdq xmm4, xmm3
	punpckhqdq xmm3, xmm5
	movdqu XMMWORD PTR [esi+16], xmm3
	movdqa xmm3, xmm4
23:
	jne 22b
	pxor xmm0, xmm2
	movdqu xmm5, XMMWORD PTR [ecx]
	pxor xmm5, xmm0
	movdqu XMMWORD PTR [ecx], xmm5
	pxor xmm6, xmm7
	movdqu xmm5, XMMWORD PTR [ecx+16]
	pxor xmm5, xmm6
	movdqu XMMWORD PTR [ecx+16], xmm5
	pxor xmm1, xmm3
	movdqu xmm5, XMMWORD PTR [ecx+32]
	pxor xmm5, xmm1
	movdqu XMMWORD PTR [ecx+32], xmm5
	movdqu xmm1, XMMWORD PTR [esi]
	movdqu xmm3, XMMWORD PTR [esi+16]
	pxor xmm1, xmm3
	movdqu xmm5, XMMWORD PTR [ecx+48]
	pxor xmm5, xmm1
	movdqu XMMWORD PTR [ecx+48], xmm5
	mov eax, DWORD PTR [esi+256]
	add eax, 128
	mov DWORD PTR [esi+256], eax
	mov eax, DWORD PTR [esi+264]
	add eax, 128
	mov DWORD PTR [esi+264], eax
	mov eax, DWORD PTR [esi+268]
	adc eax, 0
	mov DWORD PTR [esi+268], eax
	mov eax, DWORD PTR [esi+272]
	adc eax, 0
	mov DWORD PTR [esi+272], eax
	mov eax, DWORD PTR [esi+276]
	adc eax, 0
	mov DWORD PTR [esi+276], eax
	mov eax, DWORD PTR [esi+260]
	sub eax, 1
	mov DWORD PTR [esi+260], eax
	jne 21b
20:
	mov edi, DWORD PTR [esi+296]
	mov esi, DWORD PTR [esi+292]
	ret
	.p2align 6
