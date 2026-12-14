// The functions of `src/ec_brainpoolp512r1.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_public_key:
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_BRAINPOOLP512R1_COMB}
	pop ecx
	mov edx, DWORD PTR [esp+12]
	mov DWORD PTR [edx+60], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov edi, eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+60]
	bswap eax
	mov DWORD PTR [edi+2048], eax
	mov eax, DWORD PTR [ebx+56]
	bswap eax
	mov DWORD PTR [edi+2052], eax
	mov eax, DWORD PTR [ebx+52]
	bswap eax
	mov DWORD PTR [edi+2056], eax
	mov eax, DWORD PTR [ebx+48]
	bswap eax
	mov DWORD PTR [edi+2060], eax
	mov eax, DWORD PTR [ebx+44]
	bswap eax
	mov DWORD PTR [edi+2064], eax
	mov eax, DWORD PTR [ebx+40]
	bswap eax
	mov DWORD PTR [edi+2068], eax
	mov eax, DWORD PTR [ebx+36]
	bswap eax
	mov DWORD PTR [edi+2072], eax
	mov eax, DWORD PTR [ebx+32]
	bswap eax
	mov DWORD PTR [edi+2076], eax
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+2080], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+2084], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+2088], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+2092], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+2096], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+2100], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+2104], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+2108], eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+60]
	bswap eax
	mov DWORD PTR [edi+2112], eax
	mov eax, DWORD PTR [ebx+56]
	bswap eax
	mov DWORD PTR [edi+2116], eax
	mov eax, DWORD PTR [ebx+52]
	bswap eax
	mov DWORD PTR [edi+2120], eax
	mov eax, DWORD PTR [ebx+48]
	bswap eax
	mov DWORD PTR [edi+2124], eax
	mov eax, DWORD PTR [ebx+44]
	bswap eax
	mov DWORD PTR [edi+2128], eax
	mov eax, DWORD PTR [ebx+40]
	bswap eax
	mov DWORD PTR [edi+2132], eax
	mov eax, DWORD PTR [ebx+36]
	bswap eax
	mov DWORD PTR [edi+2136], eax
	mov eax, DWORD PTR [ebx+32]
	bswap eax
	mov DWORD PTR [edi+2140], eax
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+2144], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+2148], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+2152], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+2156], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+2160], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+2164], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+2168], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+2172], eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+60]
	bswap eax
	mov DWORD PTR [edi+2176], eax
	mov eax, DWORD PTR [ebx+56]
	bswap eax
	mov DWORD PTR [edi+2180], eax
	mov eax, DWORD PTR [ebx+52]
	bswap eax
	mov DWORD PTR [edi+2184], eax
	mov eax, DWORD PTR [ebx+48]
	bswap eax
	mov DWORD PTR [edi+2188], eax
	mov eax, DWORD PTR [ebx+44]
	bswap eax
	mov DWORD PTR [edi+2192], eax
	mov eax, DWORD PTR [ebx+40]
	bswap eax
	mov DWORD PTR [edi+2196], eax
	mov eax, DWORD PTR [ebx+36]
	bswap eax
	mov DWORD PTR [edi+2200], eax
	mov eax, DWORD PTR [ebx+32]
	bswap eax
	mov DWORD PTR [edi+2204], eax
	mov eax, DWORD PTR [ebx+28]
	bswap eax
	mov DWORD PTR [edi+2208], eax
	mov eax, DWORD PTR [ebx+24]
	bswap eax
	mov DWORD PTR [edi+2212], eax
	mov eax, DWORD PTR [ebx+20]
	bswap eax
	mov DWORD PTR [edi+2216], eax
	mov eax, DWORD PTR [ebx+16]
	bswap eax
	mov DWORD PTR [edi+2220], eax
	mov eax, DWORD PTR [ebx+12]
	bswap eax
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [ebx+8]
	bswap eax
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [ebx+4]
	bswap eax
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	mov DWORD PTR [edi+2236], eax
	call {vg_brainpoolp512r1_consts}
	mov esi, 64
20:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+2048]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+4096], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+4097], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+4098], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+4099], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+4100], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+4101], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+4102], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+4103], dl
	test esi, esi
	jne 20b
	mov esi, 64
21:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+832]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+4612], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+4613], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+4614], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+4615], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+4616], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+4617], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+4618], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+4619], dl
	test esi, esi
	jne 21b
	call {vg_brainpoolp512r1_comb}
	mov eax, DWORD PTR [edi+384]
	mov DWORD PTR [edi+1920], eax
	mov eax, DWORD PTR [edi+388]
	mov DWORD PTR [edi+1924], eax
	mov eax, DWORD PTR [edi+392]
	mov DWORD PTR [edi+1928], eax
	mov eax, DWORD PTR [edi+396]
	mov DWORD PTR [edi+1932], eax
	mov eax, DWORD PTR [edi+400]
	mov DWORD PTR [edi+1936], eax
	mov eax, DWORD PTR [edi+404]
	mov DWORD PTR [edi+1940], eax
	mov eax, DWORD PTR [edi+408]
	mov DWORD PTR [edi+1944], eax
	mov eax, DWORD PTR [edi+412]
	mov DWORD PTR [edi+1948], eax
	mov eax, DWORD PTR [edi+416]
	mov DWORD PTR [edi+1952], eax
	mov eax, DWORD PTR [edi+420]
	mov DWORD PTR [edi+1956], eax
	mov eax, DWORD PTR [edi+424]
	mov DWORD PTR [edi+1960], eax
	mov eax, DWORD PTR [edi+428]
	mov DWORD PTR [edi+1964], eax
	mov eax, DWORD PTR [edi+432]
	mov DWORD PTR [edi+1968], eax
	mov eax, DWORD PTR [edi+436]
	mov DWORD PTR [edi+1972], eax
	mov eax, DWORD PTR [edi+440]
	mov DWORD PTR [edi+1976], eax
	mov eax, DWORD PTR [edi+444]
	mov DWORD PTR [edi+1980], eax
	mov esi, 512
22:
	sub esi, 1
	mov eax, 1920
	mov ecx, 1920
	mov edx, 1920
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1088
	mov ecx, 1920
	mov edx, 1984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+4612]
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1920]
	mov edx, DWORD PTR [edi+1984]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1920], eax
	mov eax, DWORD PTR [edi+1924]
	mov edx, DWORD PTR [edi+1988]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1924], eax
	mov eax, DWORD PTR [edi+1928]
	mov edx, DWORD PTR [edi+1992]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1928], eax
	mov eax, DWORD PTR [edi+1932]
	mov edx, DWORD PTR [edi+1996]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1932], eax
	mov eax, DWORD PTR [edi+1936]
	mov edx, DWORD PTR [edi+2000]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1936], eax
	mov eax, DWORD PTR [edi+1940]
	mov edx, DWORD PTR [edi+2004]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1940], eax
	mov eax, DWORD PTR [edi+1944]
	mov edx, DWORD PTR [edi+2008]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1944], eax
	mov eax, DWORD PTR [edi+1948]
	mov edx, DWORD PTR [edi+2012]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1948], eax
	mov eax, DWORD PTR [edi+1952]
	mov edx, DWORD PTR [edi+2016]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1952], eax
	mov eax, DWORD PTR [edi+1956]
	mov edx, DWORD PTR [edi+2020]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1956], eax
	mov eax, DWORD PTR [edi+1960]
	mov edx, DWORD PTR [edi+2024]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1960], eax
	mov eax, DWORD PTR [edi+1964]
	mov edx, DWORD PTR [edi+2028]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1964], eax
	mov eax, DWORD PTR [edi+1968]
	mov edx, DWORD PTR [edi+2032]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1968], eax
	mov eax, DWORD PTR [edi+1972]
	mov edx, DWORD PTR [edi+2036]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1972], eax
	mov eax, DWORD PTR [edi+1976]
	mov edx, DWORD PTR [edi+2040]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1976], eax
	mov eax, DWORD PTR [edi+1980]
	mov edx, DWORD PTR [edi+2044]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1980], eax
	test esi, esi
	jne 22b
	mov eax, 1920
	mov ecx, 960
	mov edx, 2240
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 320
	mov ecx, 2240
	mov edx, 2304
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 1920
	mov ecx, 1024
	mov edx, 2496
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 320
	mov ecx, 2496
	mov edx, 2816
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	call {vg_ec8_check_d}
	mov edx, DWORD PTR [edi+1088]
	or edx, DWORD PTR [edi+1092]
	or edx, DWORD PTR [edi+1096]
	or edx, DWORD PTR [edi+1100]
	or edx, DWORD PTR [edi+1104]
	or edx, DWORD PTR [edi+1108]
	or edx, DWORD PTR [edi+1112]
	or edx, DWORD PTR [edi+1116]
	or edx, DWORD PTR [edi+1120]
	or edx, DWORD PTR [edi+1124]
	or edx, DWORD PTR [edi+1128]
	or edx, DWORD PTR [edi+1132]
	or edx, DWORD PTR [edi+1136]
	or edx, DWORD PTR [edi+1140]
	or edx, DWORD PTR [edi+1144]
	or edx, DWORD PTR [edi+1148]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+2880]
	and eax, edx
	mov DWORD PTR [edi+2880], eax
	mov ecx, DWORD PTR [edi+2880]
	mov ebx, DWORD PTR [esp+4]
	mov eax, 4
	and eax, ecx
	mov BYTE PTR [ebx], al
	mov eax, DWORD PTR [edi+2304]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+61], eax
	mov eax, DWORD PTR [edi+2308]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+57], eax
	mov eax, DWORD PTR [edi+2312]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+53], eax
	mov eax, DWORD PTR [edi+2316]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+49], eax
	mov eax, DWORD PTR [edi+2320]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+45], eax
	mov eax, DWORD PTR [edi+2324]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+41], eax
	mov eax, DWORD PTR [edi+2328]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+37], eax
	mov eax, DWORD PTR [edi+2332]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+33], eax
	mov eax, DWORD PTR [edi+2336]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+29], eax
	mov eax, DWORD PTR [edi+2340]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+25], eax
	mov eax, DWORD PTR [edi+2344]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+21], eax
	mov eax, DWORD PTR [edi+2348]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+17], eax
	mov eax, DWORD PTR [edi+2352]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+13], eax
	mov eax, DWORD PTR [edi+2356]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+9], eax
	mov eax, DWORD PTR [edi+2360]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+5], eax
	mov eax, DWORD PTR [edi+2364]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+1], eax
	mov eax, DWORD PTR [edi+2816]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+125], eax
	mov eax, DWORD PTR [edi+2820]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+121], eax
	mov eax, DWORD PTR [edi+2824]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+117], eax
	mov eax, DWORD PTR [edi+2828]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+113], eax
	mov eax, DWORD PTR [edi+2832]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+109], eax
	mov eax, DWORD PTR [edi+2836]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+105], eax
	mov eax, DWORD PTR [edi+2840]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+101], eax
	mov eax, DWORD PTR [edi+2844]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+97], eax
	mov eax, DWORD PTR [edi+2848]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+93], eax
	mov eax, DWORD PTR [edi+2852]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+89], eax
	mov eax, DWORD PTR [edi+2856]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+85], eax
	mov eax, DWORD PTR [edi+2860]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+81], eax
	mov eax, DWORD PTR [edi+2864]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+77], eax
	mov eax, DWORD PTR [edi+2868]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+73], eax
	mov eax, DWORD PTR [edi+2872]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+69], eax
	mov eax, DWORD PTR [edi+2876]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+65], eax
	mov eax, ecx
	and eax, 1
	mov edx, edi
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov ebp, DWORD PTR [edx+12]
	mov edi, DWORD PTR [edx+8]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-28]
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	mov DWORD PTR [esp+24], ecx
	lea esp, [esp+28]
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
