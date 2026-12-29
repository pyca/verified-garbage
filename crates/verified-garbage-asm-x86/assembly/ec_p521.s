// The functions of `src/ec_p521.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p521_public_key:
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
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_P521_COMB}
	pop ecx
	mov edx, DWORD PTR [esp+12]
	mov DWORD PTR [edx+60], eax
	mov eax, DWORD PTR [esp+12]
	mov DWORD PTR [eax], ebx
	mov DWORD PTR [eax+4], esi
	mov DWORD PTR [eax+8], edi
	mov edi, eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+62]
	bswap eax
	mov DWORD PTR [edi+2296], eax
	mov eax, DWORD PTR [ebx+58]
	bswap eax
	mov DWORD PTR [edi+2300], eax
	mov eax, DWORD PTR [ebx+54]
	bswap eax
	mov DWORD PTR [edi+2304], eax
	mov eax, DWORD PTR [ebx+50]
	bswap eax
	mov DWORD PTR [edi+2308], eax
	mov eax, DWORD PTR [ebx+46]
	bswap eax
	mov DWORD PTR [edi+2312], eax
	mov eax, DWORD PTR [ebx+42]
	bswap eax
	mov DWORD PTR [edi+2316], eax
	mov eax, DWORD PTR [ebx+38]
	bswap eax
	mov DWORD PTR [edi+2320], eax
	mov eax, DWORD PTR [ebx+34]
	bswap eax
	mov DWORD PTR [edi+2324], eax
	mov eax, DWORD PTR [ebx+30]
	bswap eax
	mov DWORD PTR [edi+2328], eax
	mov eax, DWORD PTR [ebx+26]
	bswap eax
	mov DWORD PTR [edi+2332], eax
	mov eax, DWORD PTR [ebx+22]
	bswap eax
	mov DWORD PTR [edi+2336], eax
	mov eax, DWORD PTR [ebx+18]
	bswap eax
	mov DWORD PTR [edi+2340], eax
	mov eax, DWORD PTR [ebx+14]
	bswap eax
	mov DWORD PTR [edi+2344], eax
	mov eax, DWORD PTR [ebx+10]
	bswap eax
	mov DWORD PTR [edi+2348], eax
	mov eax, DWORD PTR [ebx+6]
	bswap eax
	mov DWORD PTR [edi+2352], eax
	mov eax, DWORD PTR [ebx+2]
	bswap eax
	mov DWORD PTR [edi+2356], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	shr eax, 16
	mov DWORD PTR [edi+2360], eax
	mov eax, 0
	mov DWORD PTR [edi+2364], eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+62]
	bswap eax
	mov DWORD PTR [edi+2368], eax
	mov eax, DWORD PTR [ebx+58]
	bswap eax
	mov DWORD PTR [edi+2372], eax
	mov eax, DWORD PTR [ebx+54]
	bswap eax
	mov DWORD PTR [edi+2376], eax
	mov eax, DWORD PTR [ebx+50]
	bswap eax
	mov DWORD PTR [edi+2380], eax
	mov eax, DWORD PTR [ebx+46]
	bswap eax
	mov DWORD PTR [edi+2384], eax
	mov eax, DWORD PTR [ebx+42]
	bswap eax
	mov DWORD PTR [edi+2388], eax
	mov eax, DWORD PTR [ebx+38]
	bswap eax
	mov DWORD PTR [edi+2392], eax
	mov eax, DWORD PTR [ebx+34]
	bswap eax
	mov DWORD PTR [edi+2396], eax
	mov eax, DWORD PTR [ebx+30]
	bswap eax
	mov DWORD PTR [edi+2400], eax
	mov eax, DWORD PTR [ebx+26]
	bswap eax
	mov DWORD PTR [edi+2404], eax
	mov eax, DWORD PTR [ebx+22]
	bswap eax
	mov DWORD PTR [edi+2408], eax
	mov eax, DWORD PTR [ebx+18]
	bswap eax
	mov DWORD PTR [edi+2412], eax
	mov eax, DWORD PTR [ebx+14]
	bswap eax
	mov DWORD PTR [edi+2416], eax
	mov eax, DWORD PTR [ebx+10]
	bswap eax
	mov DWORD PTR [edi+2420], eax
	mov eax, DWORD PTR [ebx+6]
	bswap eax
	mov DWORD PTR [edi+2424], eax
	mov eax, DWORD PTR [ebx+2]
	bswap eax
	mov DWORD PTR [edi+2428], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	shr eax, 16
	mov DWORD PTR [edi+2432], eax
	mov eax, 0
	mov DWORD PTR [edi+2436], eax
	mov ebx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ebx+62]
	bswap eax
	mov DWORD PTR [edi+2440], eax
	mov eax, DWORD PTR [ebx+58]
	bswap eax
	mov DWORD PTR [edi+2444], eax
	mov eax, DWORD PTR [ebx+54]
	bswap eax
	mov DWORD PTR [edi+2448], eax
	mov eax, DWORD PTR [ebx+50]
	bswap eax
	mov DWORD PTR [edi+2452], eax
	mov eax, DWORD PTR [ebx+46]
	bswap eax
	mov DWORD PTR [edi+2456], eax
	mov eax, DWORD PTR [ebx+42]
	bswap eax
	mov DWORD PTR [edi+2460], eax
	mov eax, DWORD PTR [ebx+38]
	bswap eax
	mov DWORD PTR [edi+2464], eax
	mov eax, DWORD PTR [ebx+34]
	bswap eax
	mov DWORD PTR [edi+2468], eax
	mov eax, DWORD PTR [ebx+30]
	bswap eax
	mov DWORD PTR [edi+2472], eax
	mov eax, DWORD PTR [ebx+26]
	bswap eax
	mov DWORD PTR [edi+2476], eax
	mov eax, DWORD PTR [ebx+22]
	bswap eax
	mov DWORD PTR [edi+2480], eax
	mov eax, DWORD PTR [ebx+18]
	bswap eax
	mov DWORD PTR [edi+2484], eax
	mov eax, DWORD PTR [ebx+14]
	bswap eax
	mov DWORD PTR [edi+2488], eax
	mov eax, DWORD PTR [ebx+10]
	bswap eax
	mov DWORD PTR [edi+2492], eax
	mov eax, DWORD PTR [ebx+6]
	bswap eax
	mov DWORD PTR [edi+2496], eax
	mov eax, DWORD PTR [ebx+2]
	bswap eax
	mov DWORD PTR [edi+2500], eax
	mov eax, DWORD PTR [ebx]
	bswap eax
	shr eax, 16
	mov DWORD PTR [edi+2504], eax
	mov eax, 0
	mov DWORD PTR [edi+2508], eax
	call {vg_p521_setup}
	call {vg_p521_comb}
	mov eax, 1
	mov DWORD PTR [edi+6620], eax
	mov eax, 0
	mov DWORD PTR [edi+6624], eax
	mov eax, 0
	mov DWORD PTR [edi+6628], eax
	mov eax, 0
	mov DWORD PTR [edi+6632], eax
	mov eax, 0
	mov DWORD PTR [edi+6636], eax
	mov eax, 0
	mov DWORD PTR [edi+6640], eax
	mov eax, 0
	mov DWORD PTR [edi+6644], eax
	mov eax, 0
	mov DWORD PTR [edi+6648], eax
	mov eax, 8388608
	mov DWORD PTR [edi+6652], eax
	mov eax, 0
	mov DWORD PTR [edi+6656], eax
	mov eax, 0
	mov DWORD PTR [edi+6660], eax
	mov eax, 0
	mov DWORD PTR [edi+6664], eax
	mov eax, 0
	mov DWORD PTR [edi+6668], eax
	mov eax, 0
	mov DWORD PTR [edi+6672], eax
	mov eax, 0
	mov DWORD PTR [edi+6676], eax
	mov eax, 0
	mov DWORD PTR [edi+6680], eax
	mov eax, 0
	mov DWORD PTR [edi+6684], eax
	mov eax, 0
	mov DWORD PTR [edi+6688], eax
	mov eax, 0
	mov DWORD PTR [edi+6692], eax
	mov eax, -1
	mov DWORD PTR [edi+6696], eax
	mov eax, -1
	mov DWORD PTR [edi+6700], eax
	mov eax, -1
	mov DWORD PTR [edi+6704], eax
	mov eax, -1
	mov DWORD PTR [edi+6708], eax
	mov eax, -1
	mov DWORD PTR [edi+6712], eax
	mov eax, -1
	mov DWORD PTR [edi+6716], eax
	mov eax, -1
	mov DWORD PTR [edi+6720], eax
	mov eax, -8388609
	mov DWORD PTR [edi+6724], eax
	mov eax, -1
	mov DWORD PTR [edi+6728], eax
	mov eax, -1
	mov DWORD PTR [edi+6732], eax
	mov eax, -1
	mov DWORD PTR [edi+6736], eax
	mov eax, -1
	mov DWORD PTR [edi+6740], eax
	mov eax, -1
	mov DWORD PTR [edi+6744], eax
	mov eax, -1
	mov DWORD PTR [edi+6748], eax
	mov eax, -1
	mov DWORD PTR [edi+6752], eax
	mov eax, -1
	mov DWORD PTR [edi+6756], eax
	mov eax, 511
	mov DWORD PTR [edi+6760], eax
	mov eax, 0
	mov DWORD PTR [edi+6764], eax
	call {vg_inv521_mod_p}
	mov eax, DWORD PTR [edi+6132]
	mov DWORD PTR [edi+2152], eax
	mov eax, DWORD PTR [edi+6136]
	mov DWORD PTR [edi+2156], eax
	mov eax, DWORD PTR [edi+6140]
	mov DWORD PTR [edi+2160], eax
	mov eax, DWORD PTR [edi+6144]
	mov DWORD PTR [edi+2164], eax
	mov eax, DWORD PTR [edi+6148]
	mov DWORD PTR [edi+2168], eax
	mov eax, DWORD PTR [edi+6152]
	mov DWORD PTR [edi+2172], eax
	mov eax, DWORD PTR [edi+6156]
	mov DWORD PTR [edi+2176], eax
	mov eax, DWORD PTR [edi+6160]
	mov DWORD PTR [edi+2180], eax
	mov eax, DWORD PTR [edi+6164]
	mov DWORD PTR [edi+2184], eax
	mov eax, DWORD PTR [edi+6168]
	mov DWORD PTR [edi+2188], eax
	mov eax, DWORD PTR [edi+6172]
	mov DWORD PTR [edi+2192], eax
	mov eax, DWORD PTR [edi+6176]
	mov DWORD PTR [edi+2196], eax
	mov eax, DWORD PTR [edi+6180]
	mov DWORD PTR [edi+2200], eax
	mov eax, DWORD PTR [edi+6184]
	mov DWORD PTR [edi+2204], eax
	mov eax, DWORD PTR [edi+6188]
	mov DWORD PTR [edi+2208], eax
	mov eax, DWORD PTR [edi+6192]
	mov DWORD PTR [edi+2212], eax
	mov eax, DWORD PTR [edi+6196]
	mov DWORD PTR [edi+2216], eax
	mov eax, DWORD PTR [edi+6200]
	mov DWORD PTR [edi+2220], eax
	mov eax, DWORD PTR [edi+6276]
	mov DWORD PTR [edi+208], eax
	mov eax, DWORD PTR [edi+6280]
	mov DWORD PTR [edi+212], eax
	mov eax, DWORD PTR [edi+6284]
	mov DWORD PTR [edi+216], eax
	mov eax, DWORD PTR [edi+6288]
	mov DWORD PTR [edi+220], eax
	mov eax, DWORD PTR [edi+6292]
	mov DWORD PTR [edi+224], eax
	mov eax, DWORD PTR [edi+6296]
	mov DWORD PTR [edi+228], eax
	mov eax, DWORD PTR [edi+6300]
	mov DWORD PTR [edi+232], eax
	mov eax, DWORD PTR [edi+6304]
	mov DWORD PTR [edi+236], eax
	mov eax, DWORD PTR [edi+6308]
	mov DWORD PTR [edi+240], eax
	mov eax, DWORD PTR [edi+6312]
	mov DWORD PTR [edi+244], eax
	mov eax, DWORD PTR [edi+6316]
	mov DWORD PTR [edi+248], eax
	mov eax, DWORD PTR [edi+6320]
	mov DWORD PTR [edi+252], eax
	mov eax, DWORD PTR [edi+6324]
	mov DWORD PTR [edi+256], eax
	mov eax, DWORD PTR [edi+6328]
	mov DWORD PTR [edi+260], eax
	mov eax, DWORD PTR [edi+6332]
	mov DWORD PTR [edi+264], eax
	mov eax, DWORD PTR [edi+6336]
	mov DWORD PTR [edi+268], eax
	mov eax, DWORD PTR [edi+6340]
	mov DWORD PTR [edi+272], eax
	mov eax, DWORD PTR [edi+6344]
	mov DWORD PTR [edi+276], eax
	mov eax, 208
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2152
	mov ecx, 1072
	mov edx, 2512
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 352
	mov ecx, 2512
	mov edx, 2584
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2152
	mov ecx, 1144
	mov edx, 2800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 352
	mov ecx, 2800
	mov edx, 3160
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	call {vg_ec9_check_d}
	mov edx, DWORD PTR [edi+1216]
	or edx, DWORD PTR [edi+1220]
	or edx, DWORD PTR [edi+1224]
	or edx, DWORD PTR [edi+1228]
	or edx, DWORD PTR [edi+1232]
	or edx, DWORD PTR [edi+1236]
	or edx, DWORD PTR [edi+1240]
	or edx, DWORD PTR [edi+1244]
	or edx, DWORD PTR [edi+1248]
	or edx, DWORD PTR [edi+1252]
	or edx, DWORD PTR [edi+1256]
	or edx, DWORD PTR [edi+1260]
	or edx, DWORD PTR [edi+1264]
	or edx, DWORD PTR [edi+1268]
	or edx, DWORD PTR [edi+1272]
	or edx, DWORD PTR [edi+1276]
	or edx, DWORD PTR [edi+1280]
	or edx, DWORD PTR [edi+1284]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
	mov ecx, DWORD PTR [edi+3232]
	mov ebx, DWORD PTR [esp+4]
	mov eax, 4
	and eax, ecx
	mov BYTE PTR [ebx], al
	mov eax, DWORD PTR [edi+2584]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+63], eax
	mov eax, DWORD PTR [edi+2588]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+59], eax
	mov eax, DWORD PTR [edi+2592]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+55], eax
	mov eax, DWORD PTR [edi+2596]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+51], eax
	mov eax, DWORD PTR [edi+2600]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+47], eax
	mov eax, DWORD PTR [edi+2604]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+43], eax
	mov eax, DWORD PTR [edi+2608]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+39], eax
	mov eax, DWORD PTR [edi+2612]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+35], eax
	mov eax, DWORD PTR [edi+2616]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+31], eax
	mov eax, DWORD PTR [edi+2620]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+27], eax
	mov eax, DWORD PTR [edi+2624]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+23], eax
	mov eax, DWORD PTR [edi+2628]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+19], eax
	mov eax, DWORD PTR [edi+2632]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+15], eax
	mov eax, DWORD PTR [edi+2636]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+11], eax
	mov eax, DWORD PTR [edi+2640]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+7], eax
	mov eax, DWORD PTR [edi+2644]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+3], eax
	mov eax, DWORD PTR [edi+2648]
	and eax, ecx
	mov edx, eax
	shr edx, 8
	mov BYTE PTR [ebx+1], dl
	mov edx, eax
	mov BYTE PTR [ebx+2], dl
	mov eax, DWORD PTR [edi+3160]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+129], eax
	mov eax, DWORD PTR [edi+3164]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+125], eax
	mov eax, DWORD PTR [edi+3168]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+121], eax
	mov eax, DWORD PTR [edi+3172]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+117], eax
	mov eax, DWORD PTR [edi+3176]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+113], eax
	mov eax, DWORD PTR [edi+3180]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+109], eax
	mov eax, DWORD PTR [edi+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+105], eax
	mov eax, DWORD PTR [edi+3188]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+101], eax
	mov eax, DWORD PTR [edi+3192]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+97], eax
	mov eax, DWORD PTR [edi+3196]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+93], eax
	mov eax, DWORD PTR [edi+3200]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+89], eax
	mov eax, DWORD PTR [edi+3204]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+85], eax
	mov eax, DWORD PTR [edi+3208]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+81], eax
	mov eax, DWORD PTR [edi+3212]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+77], eax
	mov eax, DWORD PTR [edi+3216]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+73], eax
	mov eax, DWORD PTR [edi+3220]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+69], eax
	mov eax, DWORD PTR [edi+3224]
	and eax, ecx
	mov edx, eax
	shr edx, 8
	mov BYTE PTR [ebx+67], dl
	mov edx, eax
	mov BYTE PTR [ebx+68], dl
	mov eax, ecx
	and eax, 1
	mov edx, edi
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov edi, DWORD PTR [edx+8]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-24]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	mov DWORD PTR [esp+16], ecx
	mov DWORD PTR [esp+20], ecx
	lea esp, [esp+24]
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
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6
