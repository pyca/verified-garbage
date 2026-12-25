// The functions of `src/internal/vg_ecdsa_p521_sign_k.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_sign_k:
	call 2f
2:
	mov eax, DWORD PTR [esp]
	.byte 0x81, 192
	.long {VG_P521_COMB}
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
	mov ebx, DWORD PTR [esp+12]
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
	mov eax, DWORD PTR [edi+2440]
	shr eax, 7
	mov edx, DWORD PTR [edi+2444]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2440], eax
	mov eax, DWORD PTR [edi+2444]
	shr eax, 7
	mov edx, DWORD PTR [edi+2448]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2444], eax
	mov eax, DWORD PTR [edi+2448]
	shr eax, 7
	mov edx, DWORD PTR [edi+2452]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2448], eax
	mov eax, DWORD PTR [edi+2452]
	shr eax, 7
	mov edx, DWORD PTR [edi+2456]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2452], eax
	mov eax, DWORD PTR [edi+2456]
	shr eax, 7
	mov edx, DWORD PTR [edi+2460]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2456], eax
	mov eax, DWORD PTR [edi+2460]
	shr eax, 7
	mov edx, DWORD PTR [edi+2464]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2460], eax
	mov eax, DWORD PTR [edi+2464]
	shr eax, 7
	mov edx, DWORD PTR [edi+2468]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2464], eax
	mov eax, DWORD PTR [edi+2468]
	shr eax, 7
	mov edx, DWORD PTR [edi+2472]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2468], eax
	mov eax, DWORD PTR [edi+2472]
	shr eax, 7
	mov edx, DWORD PTR [edi+2476]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2472], eax
	mov eax, DWORD PTR [edi+2476]
	shr eax, 7
	mov edx, DWORD PTR [edi+2480]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2476], eax
	mov eax, DWORD PTR [edi+2480]
	shr eax, 7
	mov edx, DWORD PTR [edi+2484]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2480], eax
	mov eax, DWORD PTR [edi+2484]
	shr eax, 7
	mov edx, DWORD PTR [edi+2488]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2484], eax
	mov eax, DWORD PTR [edi+2488]
	shr eax, 7
	mov edx, DWORD PTR [edi+2492]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2488], eax
	mov eax, DWORD PTR [edi+2492]
	shr eax, 7
	mov edx, DWORD PTR [edi+2496]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2492], eax
	mov eax, DWORD PTR [edi+2496]
	shr eax, 7
	mov edx, DWORD PTR [edi+2500]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2496], eax
	mov eax, DWORD PTR [edi+2500]
	shr eax, 7
	mov edx, DWORD PTR [edi+2504]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2500], eax
	mov eax, DWORD PTR [edi+2504]
	shr eax, 7
	mov edx, DWORD PTR [edi+2508]
	and edx, 127
	ror edx, 7
	or eax, edx
	mov DWORD PTR [edi+2504], eax
	mov eax, DWORD PTR [edi+2508]
	shr eax, 7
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
	mov eax, 280
	mov ecx, 2584
	mov edx, 2656
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 784
	mov ecx, 2296
	mov edx, 2728
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	call {vg_ec9_check_d}
	call {vg_ec9_check_k}
	mov edx, DWORD PTR [edi+2656]
	or edx, DWORD PTR [edi+2660]
	or edx, DWORD PTR [edi+2664]
	or edx, DWORD PTR [edi+2668]
	or edx, DWORD PTR [edi+2672]
	or edx, DWORD PTR [edi+2676]
	or edx, DWORD PTR [edi+2680]
	or edx, DWORD PTR [edi+2684]
	or edx, DWORD PTR [edi+2688]
	or edx, DWORD PTR [edi+2692]
	or edx, DWORD PTR [edi+2696]
	or edx, DWORD PTR [edi+2700]
	or edx, DWORD PTR [edi+2704]
	or edx, DWORD PTR [edi+2708]
	or edx, DWORD PTR [edi+2712]
	or edx, DWORD PTR [edi+2716]
	or edx, DWORD PTR [edi+2720]
	or edx, DWORD PTR [edi+2724]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
	mov eax, 2041157063
	mov DWORD PTR [edi+6620], eax
	mov eax, -1659323435
	mov DWORD PTR [edi+6624], eax
	mov eax, -239828558
	mov DWORD PTR [edi+6628], eax
	mov eax, -1965550862
	mov DWORD PTR [edi+6632], eax
	mov eax, 711154794
	mov DWORD PTR [edi+6636], eax
	mov eax, 73876319
	mov DWORD PTR [edi+6640], eax
	mov eax, 824042974
	mov DWORD PTR [edi+6644], eax
	mov eax, -472942764
	mov DWORD PTR [edi+6648], eax
	mov eax, -1495102135
	mov DWORD PTR [edi+6652], eax
	mov eax, -458022893
	mov DWORD PTR [edi+6656], eax
	mov eax, 714737340
	mov DWORD PTR [edi+6660], eax
	mov eax, 1269807749
	mov DWORD PTR [edi+6664], eax
	mov eax, -617727570
	mov DWORD PTR [edi+6668], eax
	mov eax, 1585558827
	mov DWORD PTR [edi+6672], eax
	mov eax, -1679451228
	mov DWORD PTR [edi+6676], eax
	mov eax, -2026144707
	mov DWORD PTR [edi+6680], eax
	mov eax, 267484620
	mov DWORD PTR [edi+6684], eax
	mov eax, 113
	mov DWORD PTR [edi+6688], eax
	mov eax, 0
	mov DWORD PTR [edi+6692], eax
	mov eax, -199251916
	mov DWORD PTR [edi+6696], eax
	mov eax, -910477973
	mov DWORD PTR [edi+6700], eax
	mov eax, -20695877
	mov DWORD PTR [edi+6704], eax
	mov eax, 290614605
	mov DWORD PTR [edi+6708], eax
	mov eax, -224238991
	mov DWORD PTR [edi+6712], eax
	mov eax, 1320033130
	mov DWORD PTR [edi+6716], eax
	mov eax, -614457577
	mov DWORD PTR [edi+6720], eax
	mov eax, -1432094151
	mov DWORD PTR [edi+6724], eax
	mov eax, 458022886
	mov DWORD PTR [edi+6728], eax
	mov eax, -714737341
	mov DWORD PTR [edi+6732], eax
	mov eax, -1269807750
	mov DWORD PTR [edi+6736], eax
	mov eax, 617727569
	mov DWORD PTR [edi+6740], eax
	mov eax, -1585558828
	mov DWORD PTR [edi+6744], eax
	mov eax, 1679451227
	mov DWORD PTR [edi+6748], eax
	mov eax, 2026144706
	mov DWORD PTR [edi+6752], eax
	mov eax, -267484621
	mov DWORD PTR [edi+6756], eax
	mov eax, 398
	mov DWORD PTR [edi+6760], eax
	mov eax, 0
	mov DWORD PTR [edi+6764], eax
	call {vg_inv521_mod_n}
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
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 784
	mov ecx, 2656
	mov edx, 2800
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 784
	mov ecx, 2368
	mov edx, 2872
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 784
	mov ecx, 2440
	mov edx, 2944
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2872
	mov ecx, 2800
	mov edx, 3016
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 2944
	mov ecx, 3016
	mov edx, 3016
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_add_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 3016
	mov ecx, 2152
	mov edx, 3088
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, 352
	mov ecx, 3088
	mov edx, 3160
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov edx, DWORD PTR [edi+3160]
	or edx, DWORD PTR [edi+3164]
	or edx, DWORD PTR [edi+3168]
	or edx, DWORD PTR [edi+3172]
	or edx, DWORD PTR [edi+3176]
	or edx, DWORD PTR [edi+3180]
	or edx, DWORD PTR [edi+3184]
	or edx, DWORD PTR [edi+3188]
	or edx, DWORD PTR [edi+3192]
	or edx, DWORD PTR [edi+3196]
	or edx, DWORD PTR [edi+3200]
	or edx, DWORD PTR [edi+3204]
	or edx, DWORD PTR [edi+3208]
	or edx, DWORD PTR [edi+3212]
	or edx, DWORD PTR [edi+3216]
	or edx, DWORD PTR [edi+3220]
	or edx, DWORD PTR [edi+3224]
	or edx, DWORD PTR [edi+3228]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
	mov ecx, DWORD PTR [edi+3232]
	mov ebx, DWORD PTR [esp+4]
	mov eax, DWORD PTR [edi+2656]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+62], eax
	mov eax, DWORD PTR [edi+2660]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+58], eax
	mov eax, DWORD PTR [edi+2664]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+54], eax
	mov eax, DWORD PTR [edi+2668]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+50], eax
	mov eax, DWORD PTR [edi+2672]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+46], eax
	mov eax, DWORD PTR [edi+2676]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+42], eax
	mov eax, DWORD PTR [edi+2680]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+38], eax
	mov eax, DWORD PTR [edi+2684]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+34], eax
	mov eax, DWORD PTR [edi+2688]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+30], eax
	mov eax, DWORD PTR [edi+2692]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+26], eax
	mov eax, DWORD PTR [edi+2696]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+22], eax
	mov eax, DWORD PTR [edi+2700]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+18], eax
	mov eax, DWORD PTR [edi+2704]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+14], eax
	mov eax, DWORD PTR [edi+2708]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+10], eax
	mov eax, DWORD PTR [edi+2712]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+6], eax
	mov eax, DWORD PTR [edi+2716]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+2], eax
	mov eax, DWORD PTR [edi+2720]
	and eax, ecx
	mov edx, eax
	shr edx, 8
	mov BYTE PTR [ebx], dl
	mov edx, eax
	mov BYTE PTR [ebx+1], dl
	mov eax, DWORD PTR [edi+3160]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+128], eax
	mov eax, DWORD PTR [edi+3164]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+124], eax
	mov eax, DWORD PTR [edi+3168]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+120], eax
	mov eax, DWORD PTR [edi+3172]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+116], eax
	mov eax, DWORD PTR [edi+3176]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+112], eax
	mov eax, DWORD PTR [edi+3180]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+108], eax
	mov eax, DWORD PTR [edi+3184]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+104], eax
	mov eax, DWORD PTR [edi+3188]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+100], eax
	mov eax, DWORD PTR [edi+3192]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+96], eax
	mov eax, DWORD PTR [edi+3196]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+92], eax
	mov eax, DWORD PTR [edi+3200]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+88], eax
	mov eax, DWORD PTR [edi+3204]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+84], eax
	mov eax, DWORD PTR [edi+3208]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+80], eax
	mov eax, DWORD PTR [edi+3212]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+76], eax
	mov eax, DWORD PTR [edi+3216]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+72], eax
	mov eax, DWORD PTR [edi+3220]
	and eax, ecx
	bswap eax
	mov DWORD PTR [ebx+68], eax
	mov eax, DWORD PTR [edi+3224]
	and eax, ecx
	mov edx, eax
	shr edx, 8
	mov BYTE PTR [ebx+66], dl
	mov edx, eax
	mov BYTE PTR [ebx+67], dl
	mov eax, ecx
	and eax, 1
	mov edx, edi
	mov ebx, DWORD PTR [edx]
	mov esi, DWORD PTR [edx+4]
	mov ebp, DWORD PTR [edx+12]
	mov edi, DWORD PTR [edx+8]
	ret
	.p2align 6
