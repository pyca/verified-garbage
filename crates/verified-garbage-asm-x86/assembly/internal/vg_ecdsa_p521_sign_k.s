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
	call {vg_p521_inv_mod_p}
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
	mov edx, DWORD PTR [edi+2368]
	sub edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+2372]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2376]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2380]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2384]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2388]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2392]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2396]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2400]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2404]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2408]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2412]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2416]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2420]
	sbb edx, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+2424]
	sbb edx, DWORD PTR [edi+192]
	mov edx, DWORD PTR [edi+2428]
	sbb edx, DWORD PTR [edi+196]
	mov edx, DWORD PTR [edi+2432]
	sbb edx, DWORD PTR [edi+200]
	mov edx, DWORD PTR [edi+2436]
	sbb edx, DWORD PTR [edi+204]
	sbb eax, eax
	mov ebx, eax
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
	or edx, DWORD PTR [edi+2432]
	or edx, DWORD PTR [edi+2436]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
	mov edx, DWORD PTR [edi+2296]
	sub edx, DWORD PTR [edi+136]
	mov edx, DWORD PTR [edi+2300]
	sbb edx, DWORD PTR [edi+140]
	mov edx, DWORD PTR [edi+2304]
	sbb edx, DWORD PTR [edi+144]
	mov edx, DWORD PTR [edi+2308]
	sbb edx, DWORD PTR [edi+148]
	mov edx, DWORD PTR [edi+2312]
	sbb edx, DWORD PTR [edi+152]
	mov edx, DWORD PTR [edi+2316]
	sbb edx, DWORD PTR [edi+156]
	mov edx, DWORD PTR [edi+2320]
	sbb edx, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+2324]
	sbb edx, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+2328]
	sbb edx, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+2332]
	sbb edx, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+2336]
	sbb edx, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+2340]
	sbb edx, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+2344]
	sbb edx, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+2348]
	sbb edx, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+2352]
	sbb edx, DWORD PTR [edi+192]
	mov edx, DWORD PTR [edi+2356]
	sbb edx, DWORD PTR [edi+196]
	mov edx, DWORD PTR [edi+2360]
	sbb edx, DWORD PTR [edi+200]
	mov edx, DWORD PTR [edi+2364]
	sbb edx, DWORD PTR [edi+204]
	sbb eax, eax
	mov ebx, eax
	mov edx, DWORD PTR [edi+2296]
	or edx, DWORD PTR [edi+2300]
	or edx, DWORD PTR [edi+2304]
	or edx, DWORD PTR [edi+2308]
	or edx, DWORD PTR [edi+2312]
	or edx, DWORD PTR [edi+2316]
	or edx, DWORD PTR [edi+2320]
	or edx, DWORD PTR [edi+2324]
	or edx, DWORD PTR [edi+2328]
	or edx, DWORD PTR [edi+2332]
	or edx, DWORD PTR [edi+2336]
	or edx, DWORD PTR [edi+2340]
	or edx, DWORD PTR [edi+2344]
	or edx, DWORD PTR [edi+2348]
	or edx, DWORD PTR [edi+2352]
	or edx, DWORD PTR [edi+2356]
	or edx, DWORD PTR [edi+2360]
	or edx, DWORD PTR [edi+2364]
	mov ecx, 0
	sub ecx, edx
	sbb edx, edx
	and edx, ebx
	mov eax, DWORD PTR [edi+3232]
	and eax, edx
	mov DWORD PTR [edi+3232], eax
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
	mov eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2152], eax
	mov eax, DWORD PTR [edi+2732]
	mov DWORD PTR [edi+2156], eax
	mov eax, DWORD PTR [edi+2736]
	mov DWORD PTR [edi+2160], eax
	mov eax, DWORD PTR [edi+2740]
	mov DWORD PTR [edi+2164], eax
	mov eax, DWORD PTR [edi+2744]
	mov DWORD PTR [edi+2168], eax
	mov eax, DWORD PTR [edi+2748]
	mov DWORD PTR [edi+2172], eax
	mov eax, DWORD PTR [edi+2752]
	mov DWORD PTR [edi+2176], eax
	mov eax, DWORD PTR [edi+2756]
	mov DWORD PTR [edi+2180], eax
	mov eax, DWORD PTR [edi+2760]
	mov DWORD PTR [edi+2184], eax
	mov eax, DWORD PTR [edi+2764]
	mov DWORD PTR [edi+2188], eax
	mov eax, DWORD PTR [edi+2768]
	mov DWORD PTR [edi+2192], eax
	mov eax, DWORD PTR [edi+2772]
	mov DWORD PTR [edi+2196], eax
	mov eax, DWORD PTR [edi+2776]
	mov DWORD PTR [edi+2200], eax
	mov eax, DWORD PTR [edi+2780]
	mov DWORD PTR [edi+2204], eax
	mov eax, DWORD PTR [edi+2784]
	mov DWORD PTR [edi+2208], eax
	mov eax, DWORD PTR [edi+2788]
	mov DWORD PTR [edi+2212], eax
	mov eax, DWORD PTR [edi+2792]
	mov DWORD PTR [edi+2216], eax
	mov eax, DWORD PTR [edi+2796]
	mov DWORD PTR [edi+2220], eax
	mov eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2732]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2736]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2740]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2744]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2748]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2752]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2756]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2760]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2764]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2768]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2772]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2776]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2780]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2784]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2788]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2792]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2796]
	mov DWORD PTR [edi+2292], eax
	mov esi, 1
20:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 20b
	mov eax, 2224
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 2
21:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 21b
	mov eax, 2224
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 4
22:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 22b
	mov eax, 2224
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 8
23:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 23b
	mov eax, 2224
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 16
24:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 24b
	mov eax, 2224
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 32
25:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 25b
	mov eax, 2224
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
	mov esi, 1
26:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 26b
	mov eax, 2728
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 65
27:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 27b
	mov eax, 2224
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
	mov esi, 1
28:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 28b
	mov eax, 2728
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
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 131
29:
	sub esi, 1
	mov eax, 2152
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
	test esi, esi
	jne 29b
	mov eax, 2224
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
	mov esi, 259
210:
	sub esi, 1
	mov eax, 2152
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
	mov eax, 2728
	mov ecx, 2152
	mov edx, 2224
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_n}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, edi
	add eax, esi
	movzx eax, BYTE PTR [eax+5256]
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2152]
	mov edx, DWORD PTR [edi+2224]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2152], eax
	mov eax, DWORD PTR [edi+2156]
	mov edx, DWORD PTR [edi+2228]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2156], eax
	mov eax, DWORD PTR [edi+2160]
	mov edx, DWORD PTR [edi+2232]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2160], eax
	mov eax, DWORD PTR [edi+2164]
	mov edx, DWORD PTR [edi+2236]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2164], eax
	mov eax, DWORD PTR [edi+2168]
	mov edx, DWORD PTR [edi+2240]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2168], eax
	mov eax, DWORD PTR [edi+2172]
	mov edx, DWORD PTR [edi+2244]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2172], eax
	mov eax, DWORD PTR [edi+2176]
	mov edx, DWORD PTR [edi+2248]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2176], eax
	mov eax, DWORD PTR [edi+2180]
	mov edx, DWORD PTR [edi+2252]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2180], eax
	mov eax, DWORD PTR [edi+2184]
	mov edx, DWORD PTR [edi+2256]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2184], eax
	mov eax, DWORD PTR [edi+2188]
	mov edx, DWORD PTR [edi+2260]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2188], eax
	mov eax, DWORD PTR [edi+2192]
	mov edx, DWORD PTR [edi+2264]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2192], eax
	mov eax, DWORD PTR [edi+2196]
	mov edx, DWORD PTR [edi+2268]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2196], eax
	mov eax, DWORD PTR [edi+2200]
	mov edx, DWORD PTR [edi+2272]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2200], eax
	mov eax, DWORD PTR [edi+2204]
	mov edx, DWORD PTR [edi+2276]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2204], eax
	mov eax, DWORD PTR [edi+2208]
	mov edx, DWORD PTR [edi+2280]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2208], eax
	mov eax, DWORD PTR [edi+2212]
	mov edx, DWORD PTR [edi+2284]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2212], eax
	mov eax, DWORD PTR [edi+2216]
	mov edx, DWORD PTR [edi+2288]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2216], eax
	mov eax, DWORD PTR [edi+2220]
	mov edx, DWORD PTR [edi+2292]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2220], eax
	test esi, esi
	jne 210b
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
