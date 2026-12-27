// The functions of `src/internal/vg_sm3_compress.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm3_compress:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+96], ebx
	mov DWORD PTR [eax+100], esi
	mov DWORD PTR [eax+104], edi
	mov esi, eax
	mov edi, DWORD PTR [esp+8]
	mov ebx, DWORD PTR [esp+12]
	test ebx, ebx
	je 20f
21:
	mov eax, DWORD PTR [edi]
	bswap eax
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [edi+4]
	bswap eax
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [edi+8]
	bswap eax
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [edi+12]
	bswap eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [edi+16]
	bswap eax
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [edi+20]
	bswap eax
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [edi+24]
	bswap eax
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [edi+28]
	bswap eax
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [edi+32]
	bswap eax
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [edi+36]
	bswap eax
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [edi+40]
	bswap eax
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [edi+44]
	bswap eax
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [edi+48]
	bswap eax
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [edi+52]
	bswap eax
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [edi+56]
	bswap eax
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [edi+60]
	bswap eax
	mov DWORD PTR [esi+60], eax
	mov DWORD PTR [esi+84], edi
	mov DWORD PTR [esi+88], ebx
	mov edi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [edi+8]
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [edi+12]
	mov DWORD PTR [esi+64], eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [esi+76], eax
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [esi+72], eax
	mov eax, DWORD PTR [edi+20]
	mov ebx, eax
	xor ebx, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], ebx
	ror eax, 13
	mov DWORD PTR [esi+80], eax
	mov ecx, DWORD PTR [edi+16]
	mov eax, DWORD PTR [edi]
	mov ebx, DWORD PTR [edi+4]
	mov edi, DWORD PTR [esi]
	xor edi, DWORD PTR [esi+16]
	add edi, DWORD PTR [esi+64]
	mov edx, eax
	xor edx, ebx
	xor edx, DWORD PTR [esi+68]
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, 2043430169
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	xor ebx, ecx
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+4]
	xor ebx, DWORD PTR [esi+20]
	add ebx, DWORD PTR [esi+68]
	mov ecx, edi
	xor ecx, eax
	xor ecx, DWORD PTR [esi+64]
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, -208106958
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	xor eax, edx
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+4]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+24]
	add eax, DWORD PTR [esi+64]
	mov edx, ebx
	xor edx, edi
	xor edx, DWORD PTR [esi+68]
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, -416213915
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	xor edi, ecx
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+8]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+12]
	xor edi, DWORD PTR [esi+28]
	add edi, DWORD PTR [esi+68]
	mov ecx, eax
	xor ecx, ebx
	xor ecx, DWORD PTR [esi+64]
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, -832427829
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	xor ebx, edx
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+12]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+32]
	add ebx, DWORD PTR [esi+64]
	mov edx, edi
	xor edx, eax
	xor edx, DWORD PTR [esi+68]
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -1664855657
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	xor eax, ecx
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+16]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+36]
	add eax, DWORD PTR [esi+68]
	mov ecx, ebx
	xor ecx, edi
	xor ecx, DWORD PTR [esi+64]
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, 965255983
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	xor edi, edx
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+20]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+24]
	xor edi, DWORD PTR [esi+40]
	add edi, DWORD PTR [esi+64]
	mov edx, eax
	xor edx, ebx
	xor edx, DWORD PTR [esi+68]
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, 1930511966
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	xor ebx, ecx
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+24]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+44]
	add ebx, DWORD PTR [esi+68]
	mov ecx, edi
	xor ecx, eax
	xor ecx, DWORD PTR [esi+64]
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, -433943364
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	xor eax, edx
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+28]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+48]
	add eax, DWORD PTR [esi+64]
	mov edx, ebx
	xor edx, edi
	xor edx, DWORD PTR [esi+68]
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, -867886727
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	xor edi, ecx
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+32]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi]
	xor edi, DWORD PTR [esi+28]
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+40]
	mov DWORD PTR [esi], edi
	mov edi, DWORD PTR [esi+36]
	xor edi, DWORD PTR [esi+52]
	add edi, DWORD PTR [esi+68]
	mov ecx, eax
	xor ecx, ebx
	xor ecx, DWORD PTR [esi+64]
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, -1735773453
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	xor ebx, edx
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+36]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+4]
	xor ebx, DWORD PTR [esi+32]
	mov edx, DWORD PTR [esi+56]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+16]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+44]
	mov DWORD PTR [esi+4], ebx
	mov ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+56]
	add ebx, DWORD PTR [esi+64]
	mov edx, edi
	xor edx, eax
	xor edx, DWORD PTR [esi+68]
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, 823420391
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	xor eax, ecx
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+40]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+60]
	add eax, DWORD PTR [esi+68]
	mov ecx, ebx
	xor ecx, edi
	xor ecx, DWORD PTR [esi+64]
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, 1646840782
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	xor edi, edx
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+44]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+12]
	xor edi, DWORD PTR [esi+40]
	mov edx, DWORD PTR [esi]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+24]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+52]
	mov DWORD PTR [esi+12], edi
	mov edi, DWORD PTR [esi+48]
	xor edi, DWORD PTR [esi]
	add edi, DWORD PTR [esi+64]
	mov edx, eax
	xor edx, ebx
	xor edx, DWORD PTR [esi+68]
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, -1001285732
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	xor ebx, ecx
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+48]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+44]
	mov ecx, DWORD PTR [esi+4]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+28]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+56]
	mov DWORD PTR [esi+16], ebx
	mov ebx, DWORD PTR [esi+52]
	xor ebx, DWORD PTR [esi+4]
	add ebx, DWORD PTR [esi+68]
	mov ecx, edi
	xor ecx, eax
	xor ecx, DWORD PTR [esi+64]
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, -2002571463
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	xor eax, edx
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+52]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+48]
	mov edx, DWORD PTR [esi+8]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+32]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+60]
	mov DWORD PTR [esi+20], eax
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [esi+8]
	add eax, DWORD PTR [esi+64]
	mov edx, ebx
	xor edx, edi
	xor edx, DWORD PTR [esi+68]
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, 289824371
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	xor edi, ecx
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+56]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+24]
	xor edi, DWORD PTR [esi+52]
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+36]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi]
	mov DWORD PTR [esi+24], edi
	mov edi, DWORD PTR [esi+60]
	xor edi, DWORD PTR [esi+12]
	add edi, DWORD PTR [esi+68]
	mov ecx, eax
	xor ecx, ebx
	xor ecx, DWORD PTR [esi+64]
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, 579648742
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	xor ebx, edx
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+60]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+56]
	mov edx, DWORD PTR [esi+16]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+40]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+4]
	mov DWORD PTR [esi+28], ebx
	mov ebx, DWORD PTR [esi]
	xor ebx, DWORD PTR [esi+16]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -1651869049
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+60]
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+44]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+8]
	mov DWORD PTR [esi+32], eax
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+20]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, 991229199
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+4]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+36]
	xor edi, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+24]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+48]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+12]
	mov DWORD PTR [esi+36], edi
	mov edi, DWORD PTR [esi+8]
	xor edi, DWORD PTR [esi+24]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, 1982458398
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+8]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+4]
	mov ecx, DWORD PTR [esi+28]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+16]
	mov DWORD PTR [esi+40], ebx
	mov ebx, DWORD PTR [esi+12]
	xor ebx, DWORD PTR [esi+28]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, -330050500
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+12]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+8]
	mov edx, DWORD PTR [esi+32]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+56]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+20]
	mov DWORD PTR [esi+44], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [esi+32]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, -660100999
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+16]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+48]
	xor edi, DWORD PTR [esi+12]
	mov ecx, DWORD PTR [esi+36]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+24]
	mov DWORD PTR [esi+48], edi
	mov edi, DWORD PTR [esi+20]
	xor edi, DWORD PTR [esi+36]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, -1320201997
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+20]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+52]
	xor ebx, DWORD PTR [esi+16]
	mov edx, DWORD PTR [esi+40]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+28]
	mov DWORD PTR [esi+52], ebx
	mov ebx, DWORD PTR [esi+24]
	xor ebx, DWORD PTR [esi+40]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, 1654563303
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+24]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [esi+20]
	mov ecx, DWORD PTR [esi+44]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+4]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+32]
	mov DWORD PTR [esi+56], eax
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [esi+44]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, -985840690
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+28]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+60]
	xor edi, DWORD PTR [esi+24]
	mov edx, DWORD PTR [esi+48]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+8]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+36]
	mov DWORD PTR [esi+60], edi
	mov edi, DWORD PTR [esi+32]
	xor edi, DWORD PTR [esi+48]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, -1971681379
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+32]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi]
	xor ebx, DWORD PTR [esi+28]
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+40]
	mov DWORD PTR [esi], ebx
	mov ebx, DWORD PTR [esi+36]
	xor ebx, DWORD PTR [esi+52]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, 351604539
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+36]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+32]
	mov edx, DWORD PTR [esi+56]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+16]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+44]
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+56]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, 703209078
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+40]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+8]
	xor edi, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+48]
	mov DWORD PTR [esi+8], edi
	mov edi, DWORD PTR [esi+44]
	xor edi, DWORD PTR [esi+60]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, 1406418156
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+44]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+12]
	xor ebx, DWORD PTR [esi+40]
	mov edx, DWORD PTR [esi]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+24]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+52]
	mov DWORD PTR [esi+12], ebx
	mov ebx, DWORD PTR [esi+48]
	xor ebx, DWORD PTR [esi]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -1482130984
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+48]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [esi+44]
	mov ecx, DWORD PTR [esi+4]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+28]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+56]
	mov DWORD PTR [esi+16], eax
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+4]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, 1330705329
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+52]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+20]
	xor edi, DWORD PTR [esi+48]
	mov edx, DWORD PTR [esi+8]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+32]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+60]
	mov DWORD PTR [esi+20], edi
	mov edi, DWORD PTR [esi+56]
	xor edi, DWORD PTR [esi+8]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, -1633556638
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+56]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+24]
	xor ebx, DWORD PTR [esi+52]
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+36]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi]
	mov DWORD PTR [esi+24], ebx
	mov ebx, DWORD PTR [esi+60]
	xor ebx, DWORD PTR [esi+12]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, 1027854021
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+60]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [esi+56]
	mov edx, DWORD PTR [esi+16]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+40]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+4]
	mov DWORD PTR [esi+28], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+16]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, 2055708042
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+32]
	xor edi, DWORD PTR [esi+60]
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+44]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+8]
	mov DWORD PTR [esi+32], edi
	mov edi, DWORD PTR [esi+4]
	xor edi, DWORD PTR [esi+20]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, -183551212
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+4]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+36]
	xor ebx, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+24]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+48]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+12]
	mov DWORD PTR [esi+36], ebx
	mov ebx, DWORD PTR [esi+8]
	xor ebx, DWORD PTR [esi+24]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -367102423
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+8]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+40]
	xor eax, DWORD PTR [esi+4]
	mov ecx, DWORD PTR [esi+28]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+16]
	mov DWORD PTR [esi+40], eax
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+28]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, -734204845
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+12]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+44]
	xor edi, DWORD PTR [esi+8]
	mov edx, DWORD PTR [esi+32]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+56]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+20]
	mov DWORD PTR [esi+44], edi
	mov edi, DWORD PTR [esi+16]
	xor edi, DWORD PTR [esi+32]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, -1468409689
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+16]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+48]
	xor ebx, DWORD PTR [esi+12]
	mov ecx, DWORD PTR [esi+36]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+24]
	mov DWORD PTR [esi+48], ebx
	mov ebx, DWORD PTR [esi+20]
	xor ebx, DWORD PTR [esi+36]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, 1358147919
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+20]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+16]
	mov edx, DWORD PTR [esi+40]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+28]
	mov DWORD PTR [esi+52], eax
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [esi+40]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, -1578671458
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+24]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+56]
	xor edi, DWORD PTR [esi+20]
	mov ecx, DWORD PTR [esi+44]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+4]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+32]
	mov DWORD PTR [esi+56], edi
	mov edi, DWORD PTR [esi+28]
	xor edi, DWORD PTR [esi+44]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, 1137624381
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+28]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+60]
	xor ebx, DWORD PTR [esi+24]
	mov edx, DWORD PTR [esi+48]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+8]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+36]
	mov DWORD PTR [esi+60], ebx
	mov ebx, DWORD PTR [esi+32]
	xor ebx, DWORD PTR [esi+48]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -2019718534
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+32]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+28]
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+40]
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+52]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, 255530229
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+36]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+4]
	xor edi, DWORD PTR [esi+32]
	mov edx, DWORD PTR [esi+56]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+16]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+44]
	mov DWORD PTR [esi+4], edi
	mov edi, DWORD PTR [esi+40]
	xor edi, DWORD PTR [esi+56]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, 511060458
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+40]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+8]
	xor ebx, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+48]
	mov DWORD PTR [esi+8], ebx
	mov ebx, DWORD PTR [esi+44]
	xor ebx, DWORD PTR [esi+60]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, 1022120916
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+44]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+40]
	mov edx, DWORD PTR [esi]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+24]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+52]
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, 2044241832
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+48]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+16]
	xor edi, DWORD PTR [esi+44]
	mov ecx, DWORD PTR [esi+4]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+28]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+56]
	mov DWORD PTR [esi+16], edi
	mov edi, DWORD PTR [esi+52]
	xor edi, DWORD PTR [esi+4]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, -206483632
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+52]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+20]
	xor ebx, DWORD PTR [esi+48]
	mov edx, DWORD PTR [esi+8]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+32]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+60]
	mov DWORD PTR [esi+20], ebx
	mov ebx, DWORD PTR [esi+56]
	xor ebx, DWORD PTR [esi+8]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -412967263
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+56]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+24]
	xor eax, DWORD PTR [esi+52]
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+36]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi]
	mov DWORD PTR [esi+24], eax
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+12]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, -825934525
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+60]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+28]
	xor edi, DWORD PTR [esi+56]
	mov edx, DWORD PTR [esi+16]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+40]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+4]
	mov DWORD PTR [esi+28], edi
	mov edi, DWORD PTR [esi]
	xor edi, DWORD PTR [esi+16]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, -1651869049
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+32]
	xor ebx, DWORD PTR [esi+60]
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+44]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+8]
	mov DWORD PTR [esi+32], ebx
	mov ebx, DWORD PTR [esi+4]
	xor ebx, DWORD PTR [esi+20]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, 991229199
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+4]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi]
	mov edx, DWORD PTR [esi+24]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+48]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+12]
	mov DWORD PTR [esi+36], eax
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+24]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, 1982458398
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+8]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+40]
	xor edi, DWORD PTR [esi+4]
	mov ecx, DWORD PTR [esi+28]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+16]
	mov DWORD PTR [esi+40], edi
	mov edi, DWORD PTR [esi+12]
	xor edi, DWORD PTR [esi+28]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, -330050500
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+12]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+44]
	xor ebx, DWORD PTR [esi+8]
	mov edx, DWORD PTR [esi+32]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+56]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+20]
	mov DWORD PTR [esi+44], ebx
	mov ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+32]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, -660100999
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+16]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi+12]
	mov ecx, DWORD PTR [esi+36]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+24]
	mov DWORD PTR [esi+48], eax
	mov eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+36]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, -1320201997
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+20]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+52]
	xor edi, DWORD PTR [esi+16]
	mov edx, DWORD PTR [esi+40]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+28]
	mov DWORD PTR [esi+52], edi
	mov edi, DWORD PTR [esi+24]
	xor edi, DWORD PTR [esi+40]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, 1654563303
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+24]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+56]
	xor ebx, DWORD PTR [esi+20]
	mov ecx, DWORD PTR [esi+44]
	ror ecx, 17
	xor ebx, ecx
	mov ecx, ebx
	ror ecx, 17
	xor ebx, ecx
	ror ecx, 24
	xor ebx, ecx
	mov ecx, DWORD PTR [esi+4]
	ror ecx, 25
	xor ebx, ecx
	xor ebx, DWORD PTR [esi+32]
	mov DWORD PTR [esi+56], ebx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+44]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, -985840690
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+28]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+24]
	mov edx, DWORD PTR [esi+48]
	ror edx, 17
	xor eax, edx
	mov edx, eax
	ror edx, 17
	xor eax, edx
	ror edx, 24
	xor eax, edx
	mov edx, DWORD PTR [esi+8]
	ror edx, 25
	xor eax, edx
	xor eax, DWORD PTR [esi+36]
	mov DWORD PTR [esi+60], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+48]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, -1971681379
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+32]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi]
	xor edi, DWORD PTR [esi+28]
	mov ecx, DWORD PTR [esi+52]
	ror ecx, 17
	xor edi, ecx
	mov ecx, edi
	ror ecx, 17
	xor edi, ecx
	ror ecx, 24
	xor edi, ecx
	mov ecx, DWORD PTR [esi+12]
	ror ecx, 25
	xor edi, ecx
	xor edi, DWORD PTR [esi+40]
	mov DWORD PTR [esi], edi
	mov edi, DWORD PTR [esi+36]
	xor edi, DWORD PTR [esi+52]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, 351604539
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+36]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esi+4]
	xor ebx, DWORD PTR [esi+32]
	mov edx, DWORD PTR [esi+56]
	ror edx, 17
	xor ebx, edx
	mov edx, ebx
	ror edx, 17
	xor ebx, edx
	ror edx, 24
	xor ebx, edx
	mov edx, DWORD PTR [esi+16]
	ror edx, 25
	xor ebx, edx
	xor ebx, DWORD PTR [esi+44]
	mov DWORD PTR [esi+4], ebx
	mov ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+56]
	add ebx, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, eax
	xor eax, edi
	and edx, eax
	xor eax, edi
	xor edx, eax
	add ebx, edx
	ror eax, 23
	mov DWORD PTR [esi+64], eax
	mov eax, edi
	ror eax, 20
	mov edx, eax
	add edx, 703209078
	add edx, ecx
	ror edx, 25
	xor eax, edx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, ecx
	xor eax, DWORD PTR [esi+80]
	add edx, eax
	add edx, DWORD PTR [esi+76]
	add edx, DWORD PTR [esi+40]
	mov eax, edx
	ror eax, 23
	xor edx, eax
	ror eax, 24
	xor edx, eax
	mov eax, ecx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror ecx, 13
	mov DWORD PTR [esi+76], ecx
	mov eax, DWORD PTR [esi+8]
	xor eax, DWORD PTR [esi+36]
	mov ecx, DWORD PTR [esi+60]
	ror ecx, 17
	xor eax, ecx
	mov ecx, eax
	ror ecx, 17
	xor eax, ecx
	ror ecx, 24
	xor eax, ecx
	mov ecx, DWORD PTR [esi+20]
	ror ecx, 25
	xor eax, ecx
	xor eax, DWORD PTR [esi+48]
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+60]
	add eax, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, edi
	xor edi, ebx
	and ecx, edi
	xor edi, ebx
	xor ecx, edi
	add eax, ecx
	ror edi, 23
	mov DWORD PTR [esi+68], edi
	mov edi, ebx
	ror edi, 20
	mov ecx, edi
	add ecx, 1406418156
	add ecx, edx
	ror ecx, 25
	xor edi, ecx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, edx
	xor edi, DWORD PTR [esi+72]
	add ecx, edi
	add ecx, DWORD PTR [esi+80]
	add ecx, DWORD PTR [esi+44]
	mov edi, ecx
	ror edi, 23
	xor ecx, edi
	ror edi, 24
	xor ecx, edi
	mov edi, edx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror edx, 13
	mov DWORD PTR [esi+80], edx
	mov edi, DWORD PTR [esi+12]
	xor edi, DWORD PTR [esi+40]
	mov edx, DWORD PTR [esi]
	ror edx, 17
	xor edi, edx
	mov edx, edi
	ror edx, 17
	xor edi, edx
	ror edx, 24
	xor edi, edx
	mov edx, DWORD PTR [esi+24]
	ror edx, 25
	xor edi, edx
	xor edi, DWORD PTR [esi+52]
	mov DWORD PTR [esi+12], edi
	mov edi, DWORD PTR [esi+48]
	xor edi, DWORD PTR [esi]
	add edi, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, ebx
	xor ebx, eax
	and edx, ebx
	xor ebx, eax
	xor edx, ebx
	add edi, edx
	ror ebx, 23
	mov DWORD PTR [esi+64], ebx
	mov ebx, eax
	ror ebx, 20
	mov edx, ebx
	add edx, -1482130984
	add edx, ecx
	ror edx, 25
	xor ebx, edx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, ecx
	xor ebx, DWORD PTR [esi+76]
	add edx, ebx
	add edx, DWORD PTR [esi+72]
	add edx, DWORD PTR [esi+48]
	mov ebx, edx
	ror ebx, 23
	xor edx, ebx
	ror ebx, 24
	xor edx, ebx
	mov ebx, ecx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror ecx, 13
	mov DWORD PTR [esi+72], ecx
	mov ebx, DWORD PTR [esi+52]
	xor ebx, DWORD PTR [esi+4]
	add ebx, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, eax
	xor eax, edi
	and ecx, eax
	xor eax, edi
	xor ecx, eax
	add ebx, ecx
	ror eax, 23
	mov DWORD PTR [esi+68], eax
	mov eax, edi
	ror eax, 20
	mov ecx, eax
	add ecx, 1330705329
	add ecx, edx
	ror ecx, 25
	xor eax, ecx
	add ebx, eax
	mov eax, DWORD PTR [esi+92]
	and eax, edx
	xor eax, DWORD PTR [esi+80]
	add ecx, eax
	add ecx, DWORD PTR [esi+76]
	add ecx, DWORD PTR [esi+52]
	mov eax, ecx
	ror eax, 23
	xor ecx, eax
	ror eax, 24
	xor ecx, eax
	mov eax, edx
	xor eax, DWORD PTR [esi+72]
	mov DWORD PTR [esi+92], eax
	ror edx, 13
	mov DWORD PTR [esi+76], edx
	mov eax, DWORD PTR [esi+56]
	xor eax, DWORD PTR [esi+8]
	add eax, DWORD PTR [esi+64]
	mov edx, DWORD PTR [esi+68]
	xor edx, edi
	xor edi, ebx
	and edx, edi
	xor edi, ebx
	xor edx, edi
	add eax, edx
	ror edi, 23
	mov DWORD PTR [esi+64], edi
	mov edi, ebx
	ror edi, 20
	mov edx, edi
	add edx, -1633556638
	add edx, ecx
	ror edx, 25
	xor edi, edx
	add eax, edi
	mov edi, DWORD PTR [esi+92]
	and edi, ecx
	xor edi, DWORD PTR [esi+72]
	add edx, edi
	add edx, DWORD PTR [esi+80]
	add edx, DWORD PTR [esi+56]
	mov edi, edx
	ror edi, 23
	xor edx, edi
	ror edi, 24
	xor edx, edi
	mov edi, ecx
	xor edi, DWORD PTR [esi+76]
	mov DWORD PTR [esi+92], edi
	ror ecx, 13
	mov DWORD PTR [esi+80], ecx
	mov edi, DWORD PTR [esi+60]
	xor edi, DWORD PTR [esi+12]
	add edi, DWORD PTR [esi+68]
	mov ecx, DWORD PTR [esi+64]
	xor ecx, ebx
	xor ebx, eax
	and ecx, ebx
	xor ebx, eax
	xor ecx, ebx
	add edi, ecx
	ror ebx, 23
	mov DWORD PTR [esi+68], ebx
	mov ebx, eax
	ror ebx, 20
	mov ecx, ebx
	add ecx, 1027854021
	add ecx, edx
	ror ecx, 25
	xor ebx, ecx
	add edi, ebx
	mov ebx, DWORD PTR [esi+92]
	and ebx, edx
	xor ebx, DWORD PTR [esi+76]
	add ecx, ebx
	add ecx, DWORD PTR [esi+72]
	add ecx, DWORD PTR [esi+60]
	mov ebx, ecx
	ror ebx, 23
	xor ecx, ebx
	ror ebx, 24
	xor ecx, ebx
	mov ebx, edx
	xor ebx, DWORD PTR [esi+80]
	mov DWORD PTR [esi+92], ebx
	ror edx, 13
	mov DWORD PTR [esi+72], edx
	mov ebx, DWORD PTR [esp+4]
	xor edi, DWORD PTR [ebx]
	mov DWORD PTR [ebx], edi
	xor eax, DWORD PTR [ebx+4]
	mov DWORD PTR [ebx+4], eax
	mov edx, DWORD PTR [esi+68]
	xor edx, DWORD PTR [ebx+8]
	mov DWORD PTR [ebx+8], edx
	mov edx, DWORD PTR [esi+64]
	xor edx, DWORD PTR [ebx+12]
	mov DWORD PTR [ebx+12], edx
	xor ecx, DWORD PTR [ebx+16]
	mov DWORD PTR [ebx+16], ecx
	mov edx, DWORD PTR [esi+72]
	ror edx, 19
	xor edx, DWORD PTR [ebx+20]
	mov DWORD PTR [ebx+20], edx
	mov edx, DWORD PTR [esi+80]
	xor edx, DWORD PTR [ebx+24]
	mov DWORD PTR [ebx+24], edx
	mov edx, DWORD PTR [esi+76]
	xor edx, DWORD PTR [ebx+28]
	mov DWORD PTR [ebx+28], edx
	mov edi, DWORD PTR [esi+84]
	mov ebx, DWORD PTR [esi+88]
	add edi, 64
	sub ebx, 1
	jne 21b
20:
	mov ebx, DWORD PTR [esi+96]
	mov edi, DWORD PTR [esi+104]
	mov esi, DWORD PTR [esi+100]
	ret
	.p2align 6
