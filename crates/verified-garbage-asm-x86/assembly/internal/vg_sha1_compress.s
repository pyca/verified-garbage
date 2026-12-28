// The functions of `src/internal/vg_sha1_compress.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha1_compress:
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+72], ebx
	mov DWORD PTR [eax+80], edi
	mov DWORD PTR [eax+76], esi
	mov esi, eax
	mov ecx, DWORD PTR [esp+8]
	mov DWORD PTR [esi+84], ecx
	mov ecx, DWORD PTR [esp+12]
	mov DWORD PTR [esi+88], ecx
	test ecx, ecx
	je 20f
21:
	mov edi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [edi]
	mov ebx, DWORD PTR [edi+4]
	mov ecx, DWORD PTR [edi+8]
	mov edx, DWORD PTR [edi+12]
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [edi+16]
	mov DWORD PTR [esi+68], edx
	mov edx, DWORD PTR [esi+84]
	mov edx, DWORD PTR [edx]
	bswap edx
	mov DWORD PTR [esi], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ecx
	xor edi, DWORD PTR [esi+64]
	and edi, ebx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1518500249
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+84]
	mov ecx, DWORD PTR [ecx+4]
	bswap ecx
	mov DWORD PTR [esi+4], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, ebx
	xor edi, DWORD PTR [esi+68]
	and edi, eax
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1518500249
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+84]
	mov ebx, DWORD PTR [ebx+8]
	bswap ebx
	mov DWORD PTR [esi+8], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, eax
	xor edi, DWORD PTR [esi+64]
	and edi, edx
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1518500249
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+84]
	mov eax, DWORD PTR [eax+12]
	bswap eax
	mov DWORD PTR [esi+12], eax
	add eax, DWORD PTR [esi+64]
	mov edi, edx
	xor edi, DWORD PTR [esi+68]
	and edi, ecx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1518500249
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+84]
	mov edx, DWORD PTR [edx+16]
	bswap edx
	mov DWORD PTR [esi+16], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ecx
	xor edi, DWORD PTR [esi+64]
	and edi, ebx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1518500249
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+84]
	mov ecx, DWORD PTR [ecx+20]
	bswap ecx
	mov DWORD PTR [esi+20], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, ebx
	xor edi, DWORD PTR [esi+68]
	and edi, eax
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1518500249
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+84]
	mov ebx, DWORD PTR [ebx+24]
	bswap ebx
	mov DWORD PTR [esi+24], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, eax
	xor edi, DWORD PTR [esi+64]
	and edi, edx
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1518500249
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+84]
	mov eax, DWORD PTR [eax+28]
	bswap eax
	mov DWORD PTR [esi+28], eax
	add eax, DWORD PTR [esi+64]
	mov edi, edx
	xor edi, DWORD PTR [esi+68]
	and edi, ecx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1518500249
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+84]
	mov edx, DWORD PTR [edx+32]
	bswap edx
	mov DWORD PTR [esi+32], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ecx
	xor edi, DWORD PTR [esi+64]
	and edi, ebx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1518500249
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+84]
	mov ecx, DWORD PTR [ecx+36]
	bswap ecx
	mov DWORD PTR [esi+36], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, ebx
	xor edi, DWORD PTR [esi+68]
	and edi, eax
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1518500249
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+84]
	mov ebx, DWORD PTR [ebx+40]
	bswap ebx
	mov DWORD PTR [esi+40], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, eax
	xor edi, DWORD PTR [esi+64]
	and edi, edx
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1518500249
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+84]
	mov eax, DWORD PTR [eax+44]
	bswap eax
	mov DWORD PTR [esi+44], eax
	add eax, DWORD PTR [esi+64]
	mov edi, edx
	xor edi, DWORD PTR [esi+68]
	and edi, ecx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1518500249
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+84]
	mov edx, DWORD PTR [edx+48]
	bswap edx
	mov DWORD PTR [esi+48], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ecx
	xor edi, DWORD PTR [esi+64]
	and edi, ebx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1518500249
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+84]
	mov ecx, DWORD PTR [ecx+52]
	bswap ecx
	mov DWORD PTR [esi+52], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, ebx
	xor edi, DWORD PTR [esi+68]
	and edi, eax
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1518500249
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+84]
	mov ebx, DWORD PTR [ebx+56]
	bswap ebx
	mov DWORD PTR [esi+56], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, eax
	xor edi, DWORD PTR [esi+64]
	and edi, edx
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1518500249
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+84]
	mov eax, DWORD PTR [eax+60]
	bswap eax
	mov DWORD PTR [esi+60], eax
	add eax, DWORD PTR [esi+64]
	mov edi, edx
	xor edi, DWORD PTR [esi+68]
	and edi, ecx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1518500249
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+52]
	xor edx, DWORD PTR [esi+32]
	xor edx, DWORD PTR [esi+8]
	xor edx, DWORD PTR [esi]
	ror edx, 31
	mov DWORD PTR [esi], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ecx
	xor edi, DWORD PTR [esi+64]
	and edi, ebx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1518500249
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	xor ecx, DWORD PTR [esi+36]
	xor ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+4]
	ror ecx, 31
	mov DWORD PTR [esi+4], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, ebx
	xor edi, DWORD PTR [esi+68]
	and edi, eax
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1518500249
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+60]
	xor ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+8]
	ror ebx, 31
	mov DWORD PTR [esi+8], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, eax
	xor edi, DWORD PTR [esi+64]
	and edi, edx
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1518500249
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+12]
	ror eax, 31
	mov DWORD PTR [esi+12], eax
	add eax, DWORD PTR [esi+64]
	mov edi, edx
	xor edi, DWORD PTR [esi+68]
	and edi, ecx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1518500249
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+4]
	xor edx, DWORD PTR [esi+48]
	xor edx, DWORD PTR [esi+24]
	xor edx, DWORD PTR [esi+16]
	ror edx, 31
	mov DWORD PTR [esi+16], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1859775393
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+52]
	xor ecx, DWORD PTR [esi+28]
	xor ecx, DWORD PTR [esi+20]
	ror ecx, 31
	mov DWORD PTR [esi+20], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1859775393
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+12]
	xor ebx, DWORD PTR [esi+56]
	xor ebx, DWORD PTR [esi+32]
	xor ebx, DWORD PTR [esi+24]
	ror ebx, 31
	mov DWORD PTR [esi+24], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1859775393
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+28]
	ror eax, 31
	mov DWORD PTR [esi+28], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1859775393
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+20]
	xor edx, DWORD PTR [esi]
	xor edx, DWORD PTR [esi+40]
	xor edx, DWORD PTR [esi+32]
	ror edx, 31
	mov DWORD PTR [esi+32], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1859775393
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+24]
	xor ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+44]
	xor ecx, DWORD PTR [esi+36]
	ror ecx, 31
	mov DWORD PTR [esi+36], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1859775393
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+8]
	xor ebx, DWORD PTR [esi+48]
	xor ebx, DWORD PTR [esi+40]
	ror ebx, 31
	mov DWORD PTR [esi+40], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1859775393
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+44]
	ror eax, 31
	mov DWORD PTR [esi+44], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1859775393
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+36]
	xor edx, DWORD PTR [esi+16]
	xor edx, DWORD PTR [esi+56]
	xor edx, DWORD PTR [esi+48]
	ror edx, 31
	mov DWORD PTR [esi+48], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1859775393
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+40]
	xor ecx, DWORD PTR [esi+20]
	xor ecx, DWORD PTR [esi+60]
	xor ecx, DWORD PTR [esi+52]
	ror ecx, 31
	mov DWORD PTR [esi+52], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1859775393
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+44]
	xor ebx, DWORD PTR [esi+24]
	xor ebx, DWORD PTR [esi]
	xor ebx, DWORD PTR [esi+56]
	ror ebx, 31
	mov DWORD PTR [esi+56], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1859775393
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+60]
	ror eax, 31
	mov DWORD PTR [esi+60], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1859775393
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+52]
	xor edx, DWORD PTR [esi+32]
	xor edx, DWORD PTR [esi+8]
	xor edx, DWORD PTR [esi]
	ror edx, 31
	mov DWORD PTR [esi], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1859775393
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	xor ecx, DWORD PTR [esi+36]
	xor ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+4]
	ror ecx, 31
	mov DWORD PTR [esi+4], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1859775393
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+60]
	xor ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+8]
	ror ebx, 31
	mov DWORD PTR [esi+8], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1859775393
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+12]
	ror eax, 31
	mov DWORD PTR [esi+12], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1859775393
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+4]
	xor edx, DWORD PTR [esi+48]
	xor edx, DWORD PTR [esi+24]
	xor edx, DWORD PTR [esi+16]
	ror edx, 31
	mov DWORD PTR [esi+16], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, 1859775393
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+52]
	xor ecx, DWORD PTR [esi+28]
	xor ecx, DWORD PTR [esi+20]
	ror ecx, 31
	mov DWORD PTR [esi+20], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, 1859775393
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+12]
	xor ebx, DWORD PTR [esi+56]
	xor ebx, DWORD PTR [esi+32]
	xor ebx, DWORD PTR [esi+24]
	ror ebx, 31
	mov DWORD PTR [esi+24], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, 1859775393
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+28]
	ror eax, 31
	mov DWORD PTR [esi+28], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, 1859775393
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+20]
	xor edx, DWORD PTR [esi]
	xor edx, DWORD PTR [esi+40]
	xor edx, DWORD PTR [esi+32]
	ror edx, 31
	mov DWORD PTR [esi+32], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	and edi, ecx
	add edx, edi
	mov edi, ebx
	xor edi, ecx
	and edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -1894007588
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+24]
	xor ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+44]
	xor ecx, DWORD PTR [esi+36]
	ror ecx, 31
	mov DWORD PTR [esi+36], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	and edi, ebx
	add ecx, edi
	mov edi, eax
	xor edi, ebx
	and edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -1894007588
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+8]
	xor ebx, DWORD PTR [esi+48]
	xor ebx, DWORD PTR [esi+40]
	ror ebx, 31
	mov DWORD PTR [esi+40], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	and edi, eax
	add ebx, edi
	mov edi, edx
	xor edi, eax
	and edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -1894007588
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+44]
	ror eax, 31
	mov DWORD PTR [esi+44], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	and edi, edx
	add eax, edi
	mov edi, ecx
	xor edi, edx
	and edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -1894007588
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+36]
	xor edx, DWORD PTR [esi+16]
	xor edx, DWORD PTR [esi+56]
	xor edx, DWORD PTR [esi+48]
	ror edx, 31
	mov DWORD PTR [esi+48], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	and edi, ecx
	add edx, edi
	mov edi, ebx
	xor edi, ecx
	and edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -1894007588
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+40]
	xor ecx, DWORD PTR [esi+20]
	xor ecx, DWORD PTR [esi+60]
	xor ecx, DWORD PTR [esi+52]
	ror ecx, 31
	mov DWORD PTR [esi+52], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	and edi, ebx
	add ecx, edi
	mov edi, eax
	xor edi, ebx
	and edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -1894007588
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+44]
	xor ebx, DWORD PTR [esi+24]
	xor ebx, DWORD PTR [esi]
	xor ebx, DWORD PTR [esi+56]
	ror ebx, 31
	mov DWORD PTR [esi+56], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	and edi, eax
	add ebx, edi
	mov edi, edx
	xor edi, eax
	and edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -1894007588
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+60]
	ror eax, 31
	mov DWORD PTR [esi+60], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	and edi, edx
	add eax, edi
	mov edi, ecx
	xor edi, edx
	and edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -1894007588
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+52]
	xor edx, DWORD PTR [esi+32]
	xor edx, DWORD PTR [esi+8]
	xor edx, DWORD PTR [esi]
	ror edx, 31
	mov DWORD PTR [esi], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	and edi, ecx
	add edx, edi
	mov edi, ebx
	xor edi, ecx
	and edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -1894007588
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	xor ecx, DWORD PTR [esi+36]
	xor ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+4]
	ror ecx, 31
	mov DWORD PTR [esi+4], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	and edi, ebx
	add ecx, edi
	mov edi, eax
	xor edi, ebx
	and edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -1894007588
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+60]
	xor ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+8]
	ror ebx, 31
	mov DWORD PTR [esi+8], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	and edi, eax
	add ebx, edi
	mov edi, edx
	xor edi, eax
	and edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -1894007588
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+12]
	ror eax, 31
	mov DWORD PTR [esi+12], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	and edi, edx
	add eax, edi
	mov edi, ecx
	xor edi, edx
	and edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -1894007588
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+4]
	xor edx, DWORD PTR [esi+48]
	xor edx, DWORD PTR [esi+24]
	xor edx, DWORD PTR [esi+16]
	ror edx, 31
	mov DWORD PTR [esi+16], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	and edi, ecx
	add edx, edi
	mov edi, ebx
	xor edi, ecx
	and edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -1894007588
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+52]
	xor ecx, DWORD PTR [esi+28]
	xor ecx, DWORD PTR [esi+20]
	ror ecx, 31
	mov DWORD PTR [esi+20], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	and edi, ebx
	add ecx, edi
	mov edi, eax
	xor edi, ebx
	and edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -1894007588
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+12]
	xor ebx, DWORD PTR [esi+56]
	xor ebx, DWORD PTR [esi+32]
	xor ebx, DWORD PTR [esi+24]
	ror ebx, 31
	mov DWORD PTR [esi+24], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	and edi, eax
	add ebx, edi
	mov edi, edx
	xor edi, eax
	and edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -1894007588
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+28]
	ror eax, 31
	mov DWORD PTR [esi+28], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	and edi, edx
	add eax, edi
	mov edi, ecx
	xor edi, edx
	and edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -1894007588
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+20]
	xor edx, DWORD PTR [esi]
	xor edx, DWORD PTR [esi+40]
	xor edx, DWORD PTR [esi+32]
	ror edx, 31
	mov DWORD PTR [esi+32], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	and edi, ecx
	add edx, edi
	mov edi, ebx
	xor edi, ecx
	and edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -1894007588
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+24]
	xor ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+44]
	xor ecx, DWORD PTR [esi+36]
	ror ecx, 31
	mov DWORD PTR [esi+36], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	and edi, ebx
	add ecx, edi
	mov edi, eax
	xor edi, ebx
	and edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -1894007588
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+8]
	xor ebx, DWORD PTR [esi+48]
	xor ebx, DWORD PTR [esi+40]
	ror ebx, 31
	mov DWORD PTR [esi+40], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	and edi, eax
	add ebx, edi
	mov edi, edx
	xor edi, eax
	and edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -1894007588
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+44]
	ror eax, 31
	mov DWORD PTR [esi+44], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	and edi, edx
	add eax, edi
	mov edi, ecx
	xor edi, edx
	and edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -1894007588
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+36]
	xor edx, DWORD PTR [esi+16]
	xor edx, DWORD PTR [esi+56]
	xor edx, DWORD PTR [esi+48]
	ror edx, 31
	mov DWORD PTR [esi+48], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -899497514
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+40]
	xor ecx, DWORD PTR [esi+20]
	xor ecx, DWORD PTR [esi+60]
	xor ecx, DWORD PTR [esi+52]
	ror ecx, 31
	mov DWORD PTR [esi+52], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -899497514
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+44]
	xor ebx, DWORD PTR [esi+24]
	xor ebx, DWORD PTR [esi]
	xor ebx, DWORD PTR [esi+56]
	ror ebx, 31
	mov DWORD PTR [esi+56], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -899497514
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+60]
	ror eax, 31
	mov DWORD PTR [esi+60], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -899497514
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+52]
	xor edx, DWORD PTR [esi+32]
	xor edx, DWORD PTR [esi+8]
	xor edx, DWORD PTR [esi]
	ror edx, 31
	mov DWORD PTR [esi], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -899497514
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+56]
	xor ecx, DWORD PTR [esi+36]
	xor ecx, DWORD PTR [esi+12]
	xor ecx, DWORD PTR [esi+4]
	ror ecx, 31
	mov DWORD PTR [esi+4], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -899497514
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+60]
	xor ebx, DWORD PTR [esi+40]
	xor ebx, DWORD PTR [esi+16]
	xor ebx, DWORD PTR [esi+8]
	ror ebx, 31
	mov DWORD PTR [esi+8], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -899497514
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi]
	xor eax, DWORD PTR [esi+44]
	xor eax, DWORD PTR [esi+20]
	xor eax, DWORD PTR [esi+12]
	ror eax, 31
	mov DWORD PTR [esi+12], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -899497514
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+4]
	xor edx, DWORD PTR [esi+48]
	xor edx, DWORD PTR [esi+24]
	xor edx, DWORD PTR [esi+16]
	ror edx, 31
	mov DWORD PTR [esi+16], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -899497514
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+8]
	xor ecx, DWORD PTR [esi+52]
	xor ecx, DWORD PTR [esi+28]
	xor ecx, DWORD PTR [esi+20]
	ror ecx, 31
	mov DWORD PTR [esi+20], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -899497514
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+12]
	xor ebx, DWORD PTR [esi+56]
	xor ebx, DWORD PTR [esi+32]
	xor ebx, DWORD PTR [esi+24]
	ror ebx, 31
	mov DWORD PTR [esi+24], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -899497514
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+16]
	xor eax, DWORD PTR [esi+60]
	xor eax, DWORD PTR [esi+36]
	xor eax, DWORD PTR [esi+28]
	ror eax, 31
	mov DWORD PTR [esi+28], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -899497514
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+20]
	xor edx, DWORD PTR [esi]
	xor edx, DWORD PTR [esi+40]
	xor edx, DWORD PTR [esi+32]
	ror edx, 31
	mov DWORD PTR [esi+32], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -899497514
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+24]
	xor ecx, DWORD PTR [esi+4]
	xor ecx, DWORD PTR [esi+44]
	xor ecx, DWORD PTR [esi+36]
	ror ecx, 31
	mov DWORD PTR [esi+36], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -899497514
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+28]
	xor ebx, DWORD PTR [esi+8]
	xor ebx, DWORD PTR [esi+48]
	xor ebx, DWORD PTR [esi+40]
	ror ebx, 31
	mov DWORD PTR [esi+40], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -899497514
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+32]
	xor eax, DWORD PTR [esi+12]
	xor eax, DWORD PTR [esi+52]
	xor eax, DWORD PTR [esi+44]
	ror eax, 31
	mov DWORD PTR [esi+44], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -899497514
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edx, DWORD PTR [esi+36]
	xor edx, DWORD PTR [esi+16]
	xor edx, DWORD PTR [esi+56]
	xor edx, DWORD PTR [esi+48]
	ror edx, 31
	mov DWORD PTR [esi+48], edx
	add edx, DWORD PTR [esi+68]
	mov edi, ebx
	xor edi, ecx
	xor edi, DWORD PTR [esi+64]
	add edx, edi
	mov edi, eax
	ror edi, 27
	add edx, edi
	add edx, -899497514
	ror ebx, 2
	mov DWORD PTR [esi+68], ecx
	mov ecx, DWORD PTR [esi+40]
	xor ecx, DWORD PTR [esi+20]
	xor ecx, DWORD PTR [esi+60]
	xor ecx, DWORD PTR [esi+52]
	ror ecx, 31
	mov DWORD PTR [esi+52], ecx
	add ecx, DWORD PTR [esi+64]
	mov edi, eax
	xor edi, ebx
	xor edi, DWORD PTR [esi+68]
	add ecx, edi
	mov edi, edx
	ror edi, 27
	add ecx, edi
	add ecx, -899497514
	ror eax, 2
	mov DWORD PTR [esi+64], ebx
	mov ebx, DWORD PTR [esi+44]
	xor ebx, DWORD PTR [esi+24]
	xor ebx, DWORD PTR [esi]
	xor ebx, DWORD PTR [esi+56]
	ror ebx, 31
	mov DWORD PTR [esi+56], ebx
	add ebx, DWORD PTR [esi+68]
	mov edi, edx
	xor edi, eax
	xor edi, DWORD PTR [esi+64]
	add ebx, edi
	mov edi, ecx
	ror edi, 27
	add ebx, edi
	add ebx, -899497514
	ror edx, 2
	mov DWORD PTR [esi+68], eax
	mov eax, DWORD PTR [esi+48]
	xor eax, DWORD PTR [esi+28]
	xor eax, DWORD PTR [esi+4]
	xor eax, DWORD PTR [esi+60]
	ror eax, 31
	mov DWORD PTR [esi+60], eax
	add eax, DWORD PTR [esi+64]
	mov edi, ecx
	xor edi, edx
	xor edi, DWORD PTR [esi+68]
	add eax, edi
	mov edi, ebx
	ror edi, 27
	add eax, edi
	add eax, -899497514
	ror ecx, 2
	mov DWORD PTR [esi+64], edx
	mov edi, DWORD PTR [esp+4]
	add eax, DWORD PTR [edi]
	add ebx, DWORD PTR [edi+4]
	add ecx, DWORD PTR [edi+8]
	mov edx, DWORD PTR [esi+64]
	add edx, DWORD PTR [edi+12]
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], ebx
	mov DWORD PTR [edi+8], ecx
	mov DWORD PTR [edi+12], edx
	mov edx, DWORD PTR [esi+68]
	add edx, DWORD PTR [edi+16]
	mov DWORD PTR [edi+16], edx
	mov eax, DWORD PTR [esi+84]
	add eax, 64
	mov DWORD PTR [esi+84], eax
	mov eax, DWORD PTR [esi+88]
	sub eax, 1
	mov DWORD PTR [esi+88], eax
	jne 21b
20:
	mov ebx, DWORD PTR [esi+72]
	mov edi, DWORD PTR [esi+80]
	mov esi, DWORD PTR [esi+76]
	ret
	.p2align 6
