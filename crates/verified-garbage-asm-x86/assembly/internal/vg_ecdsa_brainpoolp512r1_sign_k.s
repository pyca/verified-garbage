// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_BRAINPOOLP512R1_COMB}
	pop ecx
	mov edx, DWORD PTR [esp+20]
	mov DWORD PTR [edx+60], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov DWORD PTR [eax+12], ebp
	mov edi, eax
	mov ebx, DWORD PTR [esp+16]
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
	mov ebx, DWORD PTR [esp+12]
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
	mov esi, 64
22:
	sub esi, 1
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+896]
	mov ebx, esi
	add ebx, ebx
	add ebx, ebx
	add ebx, ebx
	add ebx, edi
	mov edx, eax
	and edx, 1
	mov BYTE PTR [ebx+5128], dl
	mov edx, eax
	shr edx, 1
	and edx, 1
	mov BYTE PTR [ebx+5129], dl
	mov edx, eax
	shr edx, 2
	and edx, 1
	mov BYTE PTR [ebx+5130], dl
	mov edx, eax
	shr edx, 3
	and edx, 1
	mov BYTE PTR [ebx+5131], dl
	mov edx, eax
	shr edx, 4
	and edx, 1
	mov BYTE PTR [ebx+5132], dl
	mov edx, eax
	shr edx, 5
	and edx, 1
	mov BYTE PTR [ebx+5133], dl
	mov edx, eax
	shr edx, 6
	and edx, 1
	mov BYTE PTR [ebx+5134], dl
	mov edx, eax
	shr edx, 7
	and edx, 1
	mov BYTE PTR [ebx+5135], dl
	test esi, esi
	jne 22b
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
23:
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
	jne 23b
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
	mov eax, 256
	mov ecx, 2304
	mov edx, 2368
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 704
	mov ecx, 2048
	mov edx, 2432
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	call {vg_ec8_check_d}
	call {vg_ec8_check_k}
	mov edx, DWORD PTR [edi+2368]
	or edx, DWORD PTR [edi+2372]
	or edx, DWORD PTR [edi+2376]
	or edx, DWORD PTR [edi+2380]
	or edx, DWORD PTR [edi+2384]
	or edx, DWORD PTR [edi+2388]
	or edx, DWORD PTR [edi+2392]
	or edx, DWORD PTR [edi+2396]
	or edx, DWORD PTR [edi+2400]
	or edx, DWORD PTR [edi+2404]
	or edx, DWORD PTR [edi+2408]
	or edx, DWORD PTR [edi+2412]
	or edx, DWORD PTR [edi+2416]
	or edx, DWORD PTR [edi+2420]
	or edx, DWORD PTR [edi+2424]
	or edx, DWORD PTR [edi+2428]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+2880]
	and eax, edx
	mov DWORD PTR [edi+2880], eax
	mov eax, DWORD PTR [edi+768]
	mov DWORD PTR [edi+1920], eax
	mov eax, DWORD PTR [edi+772]
	mov DWORD PTR [edi+1924], eax
	mov eax, DWORD PTR [edi+776]
	mov DWORD PTR [edi+1928], eax
	mov eax, DWORD PTR [edi+780]
	mov DWORD PTR [edi+1932], eax
	mov eax, DWORD PTR [edi+784]
	mov DWORD PTR [edi+1936], eax
	mov eax, DWORD PTR [edi+788]
	mov DWORD PTR [edi+1940], eax
	mov eax, DWORD PTR [edi+792]
	mov DWORD PTR [edi+1944], eax
	mov eax, DWORD PTR [edi+796]
	mov DWORD PTR [edi+1948], eax
	mov eax, DWORD PTR [edi+800]
	mov DWORD PTR [edi+1952], eax
	mov eax, DWORD PTR [edi+804]
	mov DWORD PTR [edi+1956], eax
	mov eax, DWORD PTR [edi+808]
	mov DWORD PTR [edi+1960], eax
	mov eax, DWORD PTR [edi+812]
	mov DWORD PTR [edi+1964], eax
	mov eax, DWORD PTR [edi+816]
	mov DWORD PTR [edi+1968], eax
	mov eax, DWORD PTR [edi+820]
	mov DWORD PTR [edi+1972], eax
	mov eax, DWORD PTR [edi+824]
	mov DWORD PTR [edi+1976], eax
	mov eax, DWORD PTR [edi+828]
	mov DWORD PTR [edi+1980], eax
	mov esi, 512
24:
	sub esi, 1
	mov eax, 1920
	mov ecx, 1920
	mov edx, 1920
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2432
	mov ecx, 1920
	mov edx, 1984
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+5128]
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
	jne 24b
	mov eax, 704
	mov ecx, 2368
	mov edx, 2496
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 704
	mov ecx, 2112
	mov edx, 2560
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 704
	mov ecx, 2176
	mov edx, 2624
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2560
	mov ecx, 2496
	mov edx, 2688
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2624
	mov ecx, 2688
	mov edx, 2688
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2688
	mov ecx, 1920
	mov edx, 2752
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 320
	mov ecx, 2752
	mov edx, 2816
	push eax
	push ecx
	push edx
	push edi
	call {vg_brainpoolp512r1_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [edi+2816]
	or edx, DWORD PTR [edi+2820]
	or edx, DWORD PTR [edi+2824]
	or edx, DWORD PTR [edi+2828]
	or edx, DWORD PTR [edi+2832]
	or edx, DWORD PTR [edi+2836]
	or edx, DWORD PTR [edi+2840]
	or edx, DWORD PTR [edi+2844]
	or edx, DWORD PTR [edi+2848]
	or edx, DWORD PTR [edi+2852]
	or edx, DWORD PTR [edi+2856]
	or edx, DWORD PTR [edi+2860]
	or edx, DWORD PTR [edi+2864]
	or edx, DWORD PTR [edi+2868]
	or edx, DWORD PTR [edi+2872]
	or edx, DWORD PTR [edi+2876]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+2880]
	and eax, edx
	mov DWORD PTR [edi+2880], eax
	mov ecx, DWORD PTR [edi+2880]
	mov ebx, DWORD PTR [esp+4]
	mov eax, DWORD PTR [edi+2368]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+60], eax
	mov eax, DWORD PTR [edi+2372]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+56], eax
	mov eax, DWORD PTR [edi+2376]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+52], eax
	mov eax, DWORD PTR [edi+2380]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+48], eax
	mov eax, DWORD PTR [edi+2384]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+44], eax
	mov eax, DWORD PTR [edi+2388]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+40], eax
	mov eax, DWORD PTR [edi+2392]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+36], eax
	mov eax, DWORD PTR [edi+2396]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+32], eax
	mov eax, DWORD PTR [edi+2400]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+28], eax
	mov eax, DWORD PTR [edi+2404]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+24], eax
	mov eax, DWORD PTR [edi+2408]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+20], eax
	mov eax, DWORD PTR [edi+2412]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+16], eax
	mov eax, DWORD PTR [edi+2416]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+12], eax
	mov eax, DWORD PTR [edi+2420]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+8], eax
	mov eax, DWORD PTR [edi+2424]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+4], eax
	mov eax, DWORD PTR [edi+2428]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx], eax
	mov eax, DWORD PTR [edi+2816]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+124], eax
	mov eax, DWORD PTR [edi+2820]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+120], eax
	mov eax, DWORD PTR [edi+2824]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+116], eax
	mov eax, DWORD PTR [edi+2828]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+112], eax
	mov eax, DWORD PTR [edi+2832]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+108], eax
	mov eax, DWORD PTR [edi+2836]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+104], eax
	mov eax, DWORD PTR [edi+2840]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+100], eax
	mov eax, DWORD PTR [edi+2844]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+96], eax
	mov eax, DWORD PTR [edi+2848]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+92], eax
	mov eax, DWORD PTR [edi+2852]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+88], eax
	mov eax, DWORD PTR [edi+2856]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+84], eax
	mov eax, DWORD PTR [edi+2860]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+80], eax
	mov eax, DWORD PTR [edi+2864]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+76], eax
	mov eax, DWORD PTR [edi+2868]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+72], eax
	mov eax, DWORD PTR [edi+2872]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+68], eax
	mov eax, DWORD PTR [edi+2876]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+64], eax
	mov eax, ecx
	and eax, 1
	mov edx, edi
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov ebp, DWORD PTR [edx+12]
	mov edi, DWORD PTR [edx+8]
	ret
	.p2align 6
