// The functions of `src/internal/vg_inv384.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv384:
	mov eax, DWORD PTR [edi+2224]
	mov DWORD PTR [edi+2320], eax
	mov eax, DWORD PTR [edi+2228]
	mov DWORD PTR [edi+2324], eax
	mov eax, DWORD PTR [edi+2232]
	mov DWORD PTR [edi+2328], eax
	mov eax, DWORD PTR [edi+2236]
	mov DWORD PTR [edi+2332], eax
	mov eax, DWORD PTR [edi+2240]
	mov DWORD PTR [edi+2336], eax
	mov eax, DWORD PTR [edi+2244]
	mov DWORD PTR [edi+2340], eax
	mov eax, DWORD PTR [edi+2248]
	mov DWORD PTR [edi+2344], eax
	mov eax, DWORD PTR [edi+2252]
	mov DWORD PTR [edi+2348], eax
	mov eax, DWORD PTR [edi+2256]
	mov DWORD PTR [edi+2352], eax
	mov eax, DWORD PTR [edi+2260]
	mov DWORD PTR [edi+2356], eax
	mov eax, DWORD PTR [edi+2264]
	mov DWORD PTR [edi+2360], eax
	mov eax, DWORD PTR [edi+2268]
	mov DWORD PTR [edi+2364], eax
	mov eax, 0
	mov DWORD PTR [edi+2368], eax
	mov eax, DWORD PTR [edi+2272]
	mov DWORD PTR [edi+2372], eax
	mov eax, DWORD PTR [edi+2276]
	mov DWORD PTR [edi+2376], eax
	mov eax, DWORD PTR [edi+2280]
	mov DWORD PTR [edi+2380], eax
	mov eax, DWORD PTR [edi+2284]
	mov DWORD PTR [edi+2384], eax
	mov eax, DWORD PTR [edi+2288]
	mov DWORD PTR [edi+2388], eax
	mov eax, DWORD PTR [edi+2292]
	mov DWORD PTR [edi+2392], eax
	mov eax, DWORD PTR [edi+2296]
	mov DWORD PTR [edi+2396], eax
	mov eax, DWORD PTR [edi+2300]
	mov DWORD PTR [edi+2400], eax
	mov eax, DWORD PTR [edi+2304]
	mov DWORD PTR [edi+2404], eax
	mov eax, DWORD PTR [edi+2308]
	mov DWORD PTR [edi+2408], eax
	mov eax, DWORD PTR [edi+2312]
	mov DWORD PTR [edi+2412], eax
	mov eax, DWORD PTR [edi+2316]
	mov DWORD PTR [edi+2416], eax
	mov eax, 0
	mov DWORD PTR [edi+2420], eax
	mov eax, 0
	mov DWORD PTR [edi+2424], eax
	mov DWORD PTR [edi+2428], eax
	mov DWORD PTR [edi+2432], eax
	mov DWORD PTR [edi+2436], eax
	mov DWORD PTR [edi+2440], eax
	mov DWORD PTR [edi+2444], eax
	mov DWORD PTR [edi+2448], eax
	mov DWORD PTR [edi+2452], eax
	mov DWORD PTR [edi+2456], eax
	mov DWORD PTR [edi+2460], eax
	mov DWORD PTR [edi+2464], eax
	mov DWORD PTR [edi+2468], eax
	mov eax, 0
	mov DWORD PTR [edi+2472], eax
	mov DWORD PTR [edi+2476], eax
	mov DWORD PTR [edi+2480], eax
	mov DWORD PTR [edi+2484], eax
	mov DWORD PTR [edi+2488], eax
	mov DWORD PTR [edi+2492], eax
	mov DWORD PTR [edi+2496], eax
	mov DWORD PTR [edi+2500], eax
	mov DWORD PTR [edi+2504], eax
	mov DWORD PTR [edi+2508], eax
	mov DWORD PTR [edi+2512], eax
	mov DWORD PTR [edi+2516], eax
	mov eax, 1
	mov DWORD PTR [edi+2472], eax
	mov eax, 1
	mov DWORD PTR [edi+2736], eax
	mov eax, 30
	mov DWORD PTR [edi+2764], eax
20:
	mov eax, DWORD PTR [edi+2320]
	mov DWORD PTR [edi+2740], eax
	mov eax, DWORD PTR [edi+2372]
	mov DWORD PTR [edi+2744], eax
	mov eax, 1
	mov DWORD PTR [edi+2748], eax
	mov eax, 0
	mov DWORD PTR [edi+2752], eax
	mov eax, 0
	mov DWORD PTR [edi+2756], eax
	mov eax, 1
	mov DWORD PTR [edi+2760], eax
	mov esi, 30
21:
	sub esi, 1
	mov eax, DWORD PTR [edi+2744]
	mov edx, DWORD PTR [edi+2736]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+2736], eax
	mov ebx, DWORD PTR [edi+2740]
	mov eax, DWORD PTR [edi+2744]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+2740], ebx
	mov DWORD PTR [edi+2744], eax
	mov ebx, DWORD PTR [edi+2748]
	mov eax, DWORD PTR [edi+2756]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+2748], ebx
	mov DWORD PTR [edi+2756], eax
	mov ebx, DWORD PTR [edi+2752]
	mov eax, DWORD PTR [edi+2760]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+2752], ebx
	mov DWORD PTR [edi+2760], eax
	test esi, esi
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+2624], eax
	mov DWORD PTR [edi+2628], eax
	mov DWORD PTR [edi+2632], eax
	mov DWORD PTR [edi+2636], eax
	mov DWORD PTR [edi+2640], eax
	mov DWORD PTR [edi+2644], eax
	mov DWORD PTR [edi+2648], eax
	mov DWORD PTR [edi+2652], eax
	mov DWORD PTR [edi+2656], eax
	mov DWORD PTR [edi+2660], eax
	mov DWORD PTR [edi+2664], eax
	mov DWORD PTR [edi+2668], eax
	mov DWORD PTR [edi+2672], eax
	mov DWORD PTR [edi+2676], eax
	mov DWORD PTR [edi+2680], eax
	mov ecx, DWORD PTR [edi+2748]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2320]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2324]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2328]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2332]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2336]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2340]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2344]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2348]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2352]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2356]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2360]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2364]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2368]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2672]
	adc edx, 0
	mov DWORD PTR [ebp+2672], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2676]
	add eax, ebx
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [ebp+2680]
	adc eax, 0
	mov DWORD PTR [ebp+2680], eax
	mov ecx, DWORD PTR [edi+2752]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2372]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2376]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2380]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2384]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2388]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2392]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2396]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2400]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2404]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2408]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2412]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2416]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2420]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2672]
	adc edx, 0
	mov DWORD PTR [ebp+2672], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2676]
	add eax, ebx
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [ebp+2680]
	adc eax, 0
	mov DWORD PTR [ebp+2680], eax
	mov eax, DWORD PTR [edi+2748]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2320]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2324]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2328]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2332]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2336]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2340]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2344]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2348]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2352]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2356]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2360]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2364]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2752]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2372]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2376]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2380]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2384]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2388]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2392]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2396]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2400]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2404]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2408]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2412]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2416]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2624]
	mov ebx, DWORD PTR [edi+2628]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2520], eax
	mov eax, DWORD PTR [edi+2628]
	mov ebx, DWORD PTR [edi+2632]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2524], eax
	mov eax, DWORD PTR [edi+2632]
	mov ebx, DWORD PTR [edi+2636]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2528], eax
	mov eax, DWORD PTR [edi+2636]
	mov ebx, DWORD PTR [edi+2640]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2532], eax
	mov eax, DWORD PTR [edi+2640]
	mov ebx, DWORD PTR [edi+2644]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2536], eax
	mov eax, DWORD PTR [edi+2644]
	mov ebx, DWORD PTR [edi+2648]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2540], eax
	mov eax, DWORD PTR [edi+2648]
	mov ebx, DWORD PTR [edi+2652]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2544], eax
	mov eax, DWORD PTR [edi+2652]
	mov ebx, DWORD PTR [edi+2656]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2548], eax
	mov eax, DWORD PTR [edi+2656]
	mov ebx, DWORD PTR [edi+2660]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2552], eax
	mov eax, DWORD PTR [edi+2660]
	mov ebx, DWORD PTR [edi+2664]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2556], eax
	mov eax, DWORD PTR [edi+2664]
	mov ebx, DWORD PTR [edi+2668]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2560], eax
	mov eax, DWORD PTR [edi+2668]
	mov ebx, DWORD PTR [edi+2672]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2564], eax
	mov eax, DWORD PTR [edi+2672]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2672]
	mov ebx, ecx
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2568], eax
	mov eax, 0
	mov DWORD PTR [edi+2624], eax
	mov DWORD PTR [edi+2628], eax
	mov DWORD PTR [edi+2632], eax
	mov DWORD PTR [edi+2636], eax
	mov DWORD PTR [edi+2640], eax
	mov DWORD PTR [edi+2644], eax
	mov DWORD PTR [edi+2648], eax
	mov DWORD PTR [edi+2652], eax
	mov DWORD PTR [edi+2656], eax
	mov DWORD PTR [edi+2660], eax
	mov DWORD PTR [edi+2664], eax
	mov DWORD PTR [edi+2668], eax
	mov DWORD PTR [edi+2672], eax
	mov DWORD PTR [edi+2676], eax
	mov DWORD PTR [edi+2680], eax
	mov ecx, DWORD PTR [edi+2756]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2320]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2324]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2328]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2332]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2336]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2340]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2344]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2348]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2352]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2356]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2360]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2364]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2368]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2672]
	adc edx, 0
	mov DWORD PTR [ebp+2672], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2676]
	add eax, ebx
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [ebp+2680]
	adc eax, 0
	mov DWORD PTR [ebp+2680], eax
	mov ecx, DWORD PTR [edi+2760]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2372]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2376]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2380]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2384]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2388]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2392]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2396]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2400]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2404]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2408]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2412]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2416]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2420]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2672]
	adc edx, 0
	mov DWORD PTR [ebp+2672], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2676]
	add eax, ebx
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [ebp+2680]
	adc eax, 0
	mov DWORD PTR [ebp+2680], eax
	mov eax, DWORD PTR [edi+2756]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2320]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2324]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2328]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2332]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2336]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2340]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2344]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2348]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2352]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2356]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2360]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2364]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2760]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2372]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2376]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2380]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2384]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2388]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2392]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2396]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2400]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2404]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2408]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2412]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2416]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2624]
	mov ebx, DWORD PTR [edi+2628]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2572], eax
	mov eax, DWORD PTR [edi+2628]
	mov ebx, DWORD PTR [edi+2632]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2576], eax
	mov eax, DWORD PTR [edi+2632]
	mov ebx, DWORD PTR [edi+2636]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2580], eax
	mov eax, DWORD PTR [edi+2636]
	mov ebx, DWORD PTR [edi+2640]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2584], eax
	mov eax, DWORD PTR [edi+2640]
	mov ebx, DWORD PTR [edi+2644]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2588], eax
	mov eax, DWORD PTR [edi+2644]
	mov ebx, DWORD PTR [edi+2648]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2592], eax
	mov eax, DWORD PTR [edi+2648]
	mov ebx, DWORD PTR [edi+2652]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2596], eax
	mov eax, DWORD PTR [edi+2652]
	mov ebx, DWORD PTR [edi+2656]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2600], eax
	mov eax, DWORD PTR [edi+2656]
	mov ebx, DWORD PTR [edi+2660]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2604], eax
	mov eax, DWORD PTR [edi+2660]
	mov ebx, DWORD PTR [edi+2664]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2608], eax
	mov eax, DWORD PTR [edi+2664]
	mov ebx, DWORD PTR [edi+2668]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2612], eax
	mov eax, DWORD PTR [edi+2668]
	mov ebx, DWORD PTR [edi+2672]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2616], eax
	mov eax, DWORD PTR [edi+2672]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2672]
	mov ebx, ecx
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+2620], eax
	mov eax, DWORD PTR [edi+2520]
	mov DWORD PTR [edi+2320], eax
	mov eax, DWORD PTR [edi+2524]
	mov DWORD PTR [edi+2324], eax
	mov eax, DWORD PTR [edi+2528]
	mov DWORD PTR [edi+2328], eax
	mov eax, DWORD PTR [edi+2532]
	mov DWORD PTR [edi+2332], eax
	mov eax, DWORD PTR [edi+2536]
	mov DWORD PTR [edi+2336], eax
	mov eax, DWORD PTR [edi+2540]
	mov DWORD PTR [edi+2340], eax
	mov eax, DWORD PTR [edi+2544]
	mov DWORD PTR [edi+2344], eax
	mov eax, DWORD PTR [edi+2548]
	mov DWORD PTR [edi+2348], eax
	mov eax, DWORD PTR [edi+2552]
	mov DWORD PTR [edi+2352], eax
	mov eax, DWORD PTR [edi+2556]
	mov DWORD PTR [edi+2356], eax
	mov eax, DWORD PTR [edi+2560]
	mov DWORD PTR [edi+2360], eax
	mov eax, DWORD PTR [edi+2564]
	mov DWORD PTR [edi+2364], eax
	mov eax, DWORD PTR [edi+2568]
	mov DWORD PTR [edi+2368], eax
	mov eax, DWORD PTR [edi+2572]
	mov DWORD PTR [edi+2372], eax
	mov eax, DWORD PTR [edi+2576]
	mov DWORD PTR [edi+2376], eax
	mov eax, DWORD PTR [edi+2580]
	mov DWORD PTR [edi+2380], eax
	mov eax, DWORD PTR [edi+2584]
	mov DWORD PTR [edi+2384], eax
	mov eax, DWORD PTR [edi+2588]
	mov DWORD PTR [edi+2388], eax
	mov eax, DWORD PTR [edi+2592]
	mov DWORD PTR [edi+2392], eax
	mov eax, DWORD PTR [edi+2596]
	mov DWORD PTR [edi+2396], eax
	mov eax, DWORD PTR [edi+2600]
	mov DWORD PTR [edi+2400], eax
	mov eax, DWORD PTR [edi+2604]
	mov DWORD PTR [edi+2404], eax
	mov eax, DWORD PTR [edi+2608]
	mov DWORD PTR [edi+2408], eax
	mov eax, DWORD PTR [edi+2612]
	mov DWORD PTR [edi+2412], eax
	mov eax, DWORD PTR [edi+2616]
	mov DWORD PTR [edi+2416], eax
	mov eax, DWORD PTR [edi+2620]
	mov DWORD PTR [edi+2420], eax
	mov eax, 0
	mov DWORD PTR [edi+2624], eax
	mov DWORD PTR [edi+2628], eax
	mov DWORD PTR [edi+2632], eax
	mov DWORD PTR [edi+2636], eax
	mov DWORD PTR [edi+2640], eax
	mov DWORD PTR [edi+2644], eax
	mov DWORD PTR [edi+2648], eax
	mov DWORD PTR [edi+2652], eax
	mov DWORD PTR [edi+2656], eax
	mov DWORD PTR [edi+2660], eax
	mov DWORD PTR [edi+2664], eax
	mov DWORD PTR [edi+2668], eax
	mov DWORD PTR [edi+2672], eax
	mov DWORD PTR [edi+2676], eax
	mov ecx, DWORD PTR [edi+2748]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2424]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2428]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2432]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2436]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2440]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2444]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2448]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2452]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2456]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2460]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2464]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2468]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2672]
	add eax, ebx
	mov DWORD PTR [ebp+2672], eax
	mov eax, DWORD PTR [ebp+2676]
	adc eax, 0
	mov DWORD PTR [ebp+2676], eax
	mov ecx, DWORD PTR [edi+2752]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2472]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2476]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2480]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2484]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2488]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2492]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2496]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2500]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2504]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2508]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2512]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2516]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2672]
	add eax, ebx
	mov DWORD PTR [ebp+2672], eax
	mov eax, DWORD PTR [ebp+2676]
	adc eax, 0
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [edi+2748]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2424]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2428]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2432]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2436]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2440]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2444]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2448]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2452]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2456]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2460]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2464]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2468]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2752]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2472]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2476]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2480]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2484]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2488]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2492]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2496]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2500]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2504]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2508]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2512]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2516]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2672]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov esi, ecx
	mov eax, 0
	mov DWORD PTR [edi+2676], eax
	mov eax, DWORD PTR [edi+2624]
	mov ecx, DWORD PTR [edi+2768]
	mul ecx
	mov DWORD PTR [edi+2684], eax
	mov ecx, DWORD PTR [edi+2684]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2224]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2228]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2232]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2236]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2240]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2244]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2248]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2252]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2256]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2260]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2264]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2268]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2672]
	add eax, ebx
	mov DWORD PTR [ebp+2672], eax
	mov eax, DWORD PTR [ebp+2676]
	adc eax, 0
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [edi+2676]
	add eax, esi
	mov DWORD PTR [edi+2676], eax
	mov eax, DWORD PTR [edi+2676]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2224]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2228]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2232]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2236]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2240]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2244]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2248]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2252]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2256]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2260]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2264]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2268]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, 0
	mov DWORD PTR [edi+2732], eax
	mov eax, DWORD PTR [edi+2628]
	add eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	adc eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	adc eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	adc eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	adc eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	adc eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	adc eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	adc eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	adc eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	adc eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	adc eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	adc eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2676]
	adc eax, DWORD PTR [edi+2732]
	mov DWORD PTR [edi+2676], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2224]
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2228]
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2232]
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2236]
	mov DWORD PTR [edi+172], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2240]
	mov DWORD PTR [edi+176], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2244]
	mov DWORD PTR [edi+180], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2248]
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2252]
	mov DWORD PTR [edi+188], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2256]
	mov DWORD PTR [edi+192], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2260]
	mov DWORD PTR [edi+196], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2264]
	mov DWORD PTR [edi+200], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2268]
	mov DWORD PTR [edi+204], eax
	mov eax, DWORD PTR [edi+2676]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ebx, DWORD PTR [edi+2628]
	mov edx, DWORD PTR [edi+160]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2520], ebx
	mov ebx, DWORD PTR [edi+2632]
	mov edx, DWORD PTR [edi+164]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2524], ebx
	mov ebx, DWORD PTR [edi+2636]
	mov edx, DWORD PTR [edi+168]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2528], ebx
	mov ebx, DWORD PTR [edi+2640]
	mov edx, DWORD PTR [edi+172]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2532], ebx
	mov ebx, DWORD PTR [edi+2644]
	mov edx, DWORD PTR [edi+176]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2536], ebx
	mov ebx, DWORD PTR [edi+2648]
	mov edx, DWORD PTR [edi+180]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2540], ebx
	mov ebx, DWORD PTR [edi+2652]
	mov edx, DWORD PTR [edi+184]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2544], ebx
	mov ebx, DWORD PTR [edi+2656]
	mov edx, DWORD PTR [edi+188]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2548], ebx
	mov ebx, DWORD PTR [edi+2660]
	mov edx, DWORD PTR [edi+192]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2552], ebx
	mov ebx, DWORD PTR [edi+2664]
	mov edx, DWORD PTR [edi+196]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2556], ebx
	mov ebx, DWORD PTR [edi+2668]
	mov edx, DWORD PTR [edi+200]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2560], ebx
	mov ebx, DWORD PTR [edi+2672]
	mov edx, DWORD PTR [edi+204]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2564], ebx
	mov eax, 0
	mov DWORD PTR [edi+2624], eax
	mov DWORD PTR [edi+2628], eax
	mov DWORD PTR [edi+2632], eax
	mov DWORD PTR [edi+2636], eax
	mov DWORD PTR [edi+2640], eax
	mov DWORD PTR [edi+2644], eax
	mov DWORD PTR [edi+2648], eax
	mov DWORD PTR [edi+2652], eax
	mov DWORD PTR [edi+2656], eax
	mov DWORD PTR [edi+2660], eax
	mov DWORD PTR [edi+2664], eax
	mov DWORD PTR [edi+2668], eax
	mov DWORD PTR [edi+2672], eax
	mov DWORD PTR [edi+2676], eax
	mov ecx, DWORD PTR [edi+2756]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2424]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2428]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2432]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2436]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2440]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2444]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2448]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2452]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2456]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2460]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2464]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2468]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2672]
	add eax, ebx
	mov DWORD PTR [ebp+2672], eax
	mov eax, DWORD PTR [ebp+2676]
	adc eax, 0
	mov DWORD PTR [ebp+2676], eax
	mov ecx, DWORD PTR [edi+2760]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2472]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2476]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2480]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2484]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2488]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2492]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2496]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2500]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2504]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2508]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2512]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2516]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2672]
	add eax, ebx
	mov DWORD PTR [ebp+2672], eax
	mov eax, DWORD PTR [ebp+2676]
	adc eax, 0
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [edi+2756]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2424]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2428]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2432]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2436]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2440]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2444]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2448]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2452]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2456]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2460]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2464]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2468]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2760]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2472]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2476]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2480]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2484]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2488]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2492]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2496]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2500]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2504]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2508]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2512]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2516]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2672]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov esi, ecx
	mov eax, 0
	mov DWORD PTR [edi+2676], eax
	mov eax, DWORD PTR [edi+2624]
	mov ecx, DWORD PTR [edi+2768]
	mul ecx
	mov DWORD PTR [edi+2684], eax
	mov ecx, DWORD PTR [edi+2684]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+2224]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2624]
	adc edx, 0
	mov DWORD PTR [ebp+2624], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2228]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2628]
	adc edx, 0
	mov DWORD PTR [ebp+2628], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2232]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2632]
	adc edx, 0
	mov DWORD PTR [ebp+2632], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2236]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2636]
	adc edx, 0
	mov DWORD PTR [ebp+2636], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2240]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2640]
	adc edx, 0
	mov DWORD PTR [ebp+2640], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2244]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2644]
	adc edx, 0
	mov DWORD PTR [ebp+2644], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2248]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2648]
	adc edx, 0
	mov DWORD PTR [ebp+2648], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2252]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2652]
	adc edx, 0
	mov DWORD PTR [ebp+2652], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2256]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2656]
	adc edx, 0
	mov DWORD PTR [ebp+2656], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2260]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2660]
	adc edx, 0
	mov DWORD PTR [ebp+2660], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2264]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2664]
	adc edx, 0
	mov DWORD PTR [ebp+2664], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+2268]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+2668]
	adc edx, 0
	mov DWORD PTR [ebp+2668], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+2672]
	add eax, ebx
	mov DWORD PTR [ebp+2672], eax
	mov eax, DWORD PTR [ebp+2676]
	adc eax, 0
	mov DWORD PTR [ebp+2676], eax
	mov eax, DWORD PTR [edi+2676]
	add eax, esi
	mov DWORD PTR [edi+2676], eax
	mov eax, DWORD PTR [edi+2676]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2224]
	and eax, ecx
	mov DWORD PTR [edi+2684], eax
	mov eax, DWORD PTR [edi+2228]
	and eax, ecx
	mov DWORD PTR [edi+2688], eax
	mov eax, DWORD PTR [edi+2232]
	and eax, ecx
	mov DWORD PTR [edi+2692], eax
	mov eax, DWORD PTR [edi+2236]
	and eax, ecx
	mov DWORD PTR [edi+2696], eax
	mov eax, DWORD PTR [edi+2240]
	and eax, ecx
	mov DWORD PTR [edi+2700], eax
	mov eax, DWORD PTR [edi+2244]
	and eax, ecx
	mov DWORD PTR [edi+2704], eax
	mov eax, DWORD PTR [edi+2248]
	and eax, ecx
	mov DWORD PTR [edi+2708], eax
	mov eax, DWORD PTR [edi+2252]
	and eax, ecx
	mov DWORD PTR [edi+2712], eax
	mov eax, DWORD PTR [edi+2256]
	and eax, ecx
	mov DWORD PTR [edi+2716], eax
	mov eax, DWORD PTR [edi+2260]
	and eax, ecx
	mov DWORD PTR [edi+2720], eax
	mov eax, DWORD PTR [edi+2264]
	and eax, ecx
	mov DWORD PTR [edi+2724], eax
	mov eax, DWORD PTR [edi+2268]
	and eax, ecx
	mov DWORD PTR [edi+2728], eax
	mov eax, 0
	mov DWORD PTR [edi+2732], eax
	mov eax, DWORD PTR [edi+2628]
	add eax, DWORD PTR [edi+2684]
	mov DWORD PTR [edi+2628], eax
	mov eax, DWORD PTR [edi+2632]
	adc eax, DWORD PTR [edi+2688]
	mov DWORD PTR [edi+2632], eax
	mov eax, DWORD PTR [edi+2636]
	adc eax, DWORD PTR [edi+2692]
	mov DWORD PTR [edi+2636], eax
	mov eax, DWORD PTR [edi+2640]
	adc eax, DWORD PTR [edi+2696]
	mov DWORD PTR [edi+2640], eax
	mov eax, DWORD PTR [edi+2644]
	adc eax, DWORD PTR [edi+2700]
	mov DWORD PTR [edi+2644], eax
	mov eax, DWORD PTR [edi+2648]
	adc eax, DWORD PTR [edi+2704]
	mov DWORD PTR [edi+2648], eax
	mov eax, DWORD PTR [edi+2652]
	adc eax, DWORD PTR [edi+2708]
	mov DWORD PTR [edi+2652], eax
	mov eax, DWORD PTR [edi+2656]
	adc eax, DWORD PTR [edi+2712]
	mov DWORD PTR [edi+2656], eax
	mov eax, DWORD PTR [edi+2660]
	adc eax, DWORD PTR [edi+2716]
	mov DWORD PTR [edi+2660], eax
	mov eax, DWORD PTR [edi+2664]
	adc eax, DWORD PTR [edi+2720]
	mov DWORD PTR [edi+2664], eax
	mov eax, DWORD PTR [edi+2668]
	adc eax, DWORD PTR [edi+2724]
	mov DWORD PTR [edi+2668], eax
	mov eax, DWORD PTR [edi+2672]
	adc eax, DWORD PTR [edi+2728]
	mov DWORD PTR [edi+2672], eax
	mov eax, DWORD PTR [edi+2676]
	adc eax, DWORD PTR [edi+2732]
	mov DWORD PTR [edi+2676], eax
	mov eax, DWORD PTR [edi+2628]
	sub eax, DWORD PTR [edi+2224]
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+2632]
	sbb eax, DWORD PTR [edi+2228]
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+2636]
	sbb eax, DWORD PTR [edi+2232]
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+2640]
	sbb eax, DWORD PTR [edi+2236]
	mov DWORD PTR [edi+172], eax
	mov eax, DWORD PTR [edi+2644]
	sbb eax, DWORD PTR [edi+2240]
	mov DWORD PTR [edi+176], eax
	mov eax, DWORD PTR [edi+2648]
	sbb eax, DWORD PTR [edi+2244]
	mov DWORD PTR [edi+180], eax
	mov eax, DWORD PTR [edi+2652]
	sbb eax, DWORD PTR [edi+2248]
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [edi+2656]
	sbb eax, DWORD PTR [edi+2252]
	mov DWORD PTR [edi+188], eax
	mov eax, DWORD PTR [edi+2660]
	sbb eax, DWORD PTR [edi+2256]
	mov DWORD PTR [edi+192], eax
	mov eax, DWORD PTR [edi+2664]
	sbb eax, DWORD PTR [edi+2260]
	mov DWORD PTR [edi+196], eax
	mov eax, DWORD PTR [edi+2668]
	sbb eax, DWORD PTR [edi+2264]
	mov DWORD PTR [edi+200], eax
	mov eax, DWORD PTR [edi+2672]
	sbb eax, DWORD PTR [edi+2268]
	mov DWORD PTR [edi+204], eax
	mov eax, DWORD PTR [edi+2676]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ebx, DWORD PTR [edi+2628]
	mov edx, DWORD PTR [edi+160]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2472], ebx
	mov ebx, DWORD PTR [edi+2632]
	mov edx, DWORD PTR [edi+164]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2476], ebx
	mov ebx, DWORD PTR [edi+2636]
	mov edx, DWORD PTR [edi+168]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2480], ebx
	mov ebx, DWORD PTR [edi+2640]
	mov edx, DWORD PTR [edi+172]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2484], ebx
	mov ebx, DWORD PTR [edi+2644]
	mov edx, DWORD PTR [edi+176]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2488], ebx
	mov ebx, DWORD PTR [edi+2648]
	mov edx, DWORD PTR [edi+180]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2492], ebx
	mov ebx, DWORD PTR [edi+2652]
	mov edx, DWORD PTR [edi+184]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2496], ebx
	mov ebx, DWORD PTR [edi+2656]
	mov edx, DWORD PTR [edi+188]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2500], ebx
	mov ebx, DWORD PTR [edi+2660]
	mov edx, DWORD PTR [edi+192]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2504], ebx
	mov ebx, DWORD PTR [edi+2664]
	mov edx, DWORD PTR [edi+196]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2508], ebx
	mov ebx, DWORD PTR [edi+2668]
	mov edx, DWORD PTR [edi+200]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2512], ebx
	mov ebx, DWORD PTR [edi+2672]
	mov edx, DWORD PTR [edi+204]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+2516], ebx
	mov eax, DWORD PTR [edi+2520]
	mov DWORD PTR [edi+2424], eax
	mov eax, DWORD PTR [edi+2524]
	mov DWORD PTR [edi+2428], eax
	mov eax, DWORD PTR [edi+2528]
	mov DWORD PTR [edi+2432], eax
	mov eax, DWORD PTR [edi+2532]
	mov DWORD PTR [edi+2436], eax
	mov eax, DWORD PTR [edi+2536]
	mov DWORD PTR [edi+2440], eax
	mov eax, DWORD PTR [edi+2540]
	mov DWORD PTR [edi+2444], eax
	mov eax, DWORD PTR [edi+2544]
	mov DWORD PTR [edi+2448], eax
	mov eax, DWORD PTR [edi+2548]
	mov DWORD PTR [edi+2452], eax
	mov eax, DWORD PTR [edi+2552]
	mov DWORD PTR [edi+2456], eax
	mov eax, DWORD PTR [edi+2556]
	mov DWORD PTR [edi+2460], eax
	mov eax, DWORD PTR [edi+2560]
	mov DWORD PTR [edi+2464], eax
	mov eax, DWORD PTR [edi+2564]
	mov DWORD PTR [edi+2468], eax
	mov esi, DWORD PTR [edi+2764]
	sub esi, 1
	mov DWORD PTR [edi+2764], esi
	test esi, esi
	jne 20b
	mov eax, DWORD PTR [edi+2772]
	mov DWORD PTR [edi+2520], eax
	mov eax, DWORD PTR [edi+2776]
	mov DWORD PTR [edi+2524], eax
	mov eax, DWORD PTR [edi+2780]
	mov DWORD PTR [edi+2528], eax
	mov eax, DWORD PTR [edi+2784]
	mov DWORD PTR [edi+2532], eax
	mov eax, DWORD PTR [edi+2788]
	mov DWORD PTR [edi+2536], eax
	mov eax, DWORD PTR [edi+2792]
	mov DWORD PTR [edi+2540], eax
	mov eax, DWORD PTR [edi+2796]
	mov DWORD PTR [edi+2544], eax
	mov eax, DWORD PTR [edi+2800]
	mov DWORD PTR [edi+2548], eax
	mov eax, DWORD PTR [edi+2804]
	mov DWORD PTR [edi+2552], eax
	mov eax, DWORD PTR [edi+2808]
	mov DWORD PTR [edi+2556], eax
	mov eax, DWORD PTR [edi+2812]
	mov DWORD PTR [edi+2560], eax
	mov eax, DWORD PTR [edi+2816]
	mov DWORD PTR [edi+2564], eax
	mov eax, DWORD PTR [edi+2820]
	mov DWORD PTR [edi+2572], eax
	mov eax, DWORD PTR [edi+2824]
	mov DWORD PTR [edi+2576], eax
	mov eax, DWORD PTR [edi+2828]
	mov DWORD PTR [edi+2580], eax
	mov eax, DWORD PTR [edi+2832]
	mov DWORD PTR [edi+2584], eax
	mov eax, DWORD PTR [edi+2836]
	mov DWORD PTR [edi+2588], eax
	mov eax, DWORD PTR [edi+2840]
	mov DWORD PTR [edi+2592], eax
	mov eax, DWORD PTR [edi+2844]
	mov DWORD PTR [edi+2596], eax
	mov eax, DWORD PTR [edi+2848]
	mov DWORD PTR [edi+2600], eax
	mov eax, DWORD PTR [edi+2852]
	mov DWORD PTR [edi+2604], eax
	mov eax, DWORD PTR [edi+2856]
	mov DWORD PTR [edi+2608], eax
	mov eax, DWORD PTR [edi+2860]
	mov DWORD PTR [edi+2612], eax
	mov eax, DWORD PTR [edi+2864]
	mov DWORD PTR [edi+2616], eax
	mov eax, DWORD PTR [edi+2320]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+2520]
	mov edx, DWORD PTR [edi+2572]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2520], eax
	mov eax, DWORD PTR [edi+2524]
	mov edx, DWORD PTR [edi+2576]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2524], eax
	mov eax, DWORD PTR [edi+2528]
	mov edx, DWORD PTR [edi+2580]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2528], eax
	mov eax, DWORD PTR [edi+2532]
	mov edx, DWORD PTR [edi+2584]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2532], eax
	mov eax, DWORD PTR [edi+2536]
	mov edx, DWORD PTR [edi+2588]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2536], eax
	mov eax, DWORD PTR [edi+2540]
	mov edx, DWORD PTR [edi+2592]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2540], eax
	mov eax, DWORD PTR [edi+2544]
	mov edx, DWORD PTR [edi+2596]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2544], eax
	mov eax, DWORD PTR [edi+2548]
	mov edx, DWORD PTR [edi+2600]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2548], eax
	mov eax, DWORD PTR [edi+2552]
	mov edx, DWORD PTR [edi+2604]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2552], eax
	mov eax, DWORD PTR [edi+2556]
	mov edx, DWORD PTR [edi+2608]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2556], eax
	mov eax, DWORD PTR [edi+2560]
	mov edx, DWORD PTR [edi+2612]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2560], eax
	mov eax, DWORD PTR [edi+2564]
	mov edx, DWORD PTR [edi+2616]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+2564], eax
	ret
	.p2align 6
