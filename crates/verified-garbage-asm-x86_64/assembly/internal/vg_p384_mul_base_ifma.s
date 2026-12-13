// The functions of `src/internal/vg_p384_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_base_ifma:
	mov QWORD PTR [rdi+1456], rbx
	mov QWORD PTR [rdi+1464], rbp
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	movabs rax, -8536024116973704378
	mov QWORD PTR [rdi+3968], rax
	movabs rax, 6049171194801269826
	mov QWORD PTR [rdi+3976], rax
	movabs rax, 2039665808462080272
	mov QWORD PTR [rdi+3984], rax
	xor eax, eax
	mov QWORD PTR [rdi+3992], rax
	mov QWORD PTR [rdi+4000], rax
	mov QWORD PTR [rdi+4008], rax
	mov QWORD PTR [rdi+4016], rax
	mov r8, QWORD PTR [rdi+3968]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+3968], r8
	mov r8, QWORD PTR [rdi+3976]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+3976], r8
	mov r8, QWORD PTR [rdi+3984]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+3984], r8
	mov r8, QWORD PTR [rdi+3992]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+3992], r8
	mov r8, QWORD PTR [rdi+4000]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+4000], r8
	mov r8, QWORD PTR [rdi+4008]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+4008], r8
	mov r8, QWORD PTR [rdi+4016]
	adc r8, 0
	mov QWORD PTR [rdi+4016], r8
	xor ebx, ebx
20:
	movzx eax, BYTE PTR [rdi+rbx*1+3968]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7168], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7169], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7170], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7171], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7172], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7173], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7174], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+7175], dl
	add rbx, 1
	cmp rbx, 56
	jne 20b
	mov rax, QWORD PTR [rdi+7170]
	mov QWORD PTR [rdi+2240], rax
	mov rax, QWORD PTR [rdi+7178]
	mov QWORD PTR [rdi+2248], rax
	mov rax, QWORD PTR [rdi+7186]
	mov QWORD PTR [rdi+2256], rax
	mov rax, QWORD PTR [rdi+7194]
	mov QWORD PTR [rdi+2264], rax
	mov rax, QWORD PTR [rdi+7202]
	mov QWORD PTR [rdi+2272], rax
	mov rax, QWORD PTR [rdi+7210]
	mov QWORD PTR [rdi+2280], rax
	mov rax, QWORD PTR [rdi+7218]
	mov QWORD PTR [rdi+2288], rax
	mov rax, QWORD PTR [rdi+7226]
	mov QWORD PTR [rdi+2296], rax
	mov rax, QWORD PTR [rdi+7234]
	mov QWORD PTR [rdi+2304], rax
	mov rax, QWORD PTR [rdi+7242]
	mov QWORD PTR [rdi+2312], rax
	mov rax, QWORD PTR [rdi+7250]
	mov QWORD PTR [rdi+2320], rax
	mov rax, QWORD PTR [rdi+7258]
	mov QWORD PTR [rdi+2328], rax
	mov rax, QWORD PTR [rdi+7266]
	mov QWORD PTR [rdi+2336], rax
	mov rax, QWORD PTR [rdi+7274]
	mov QWORD PTR [rdi+2344], rax
	mov rax, QWORD PTR [rdi+7282]
	mov QWORD PTR [rdi+2352], rax
	mov rax, QWORD PTR [rdi+7290]
	mov QWORD PTR [rdi+2360], rax
	mov rax, QWORD PTR [rdi+7298]
	mov QWORD PTR [rdi+2368], rax
	mov rax, QWORD PTR [rdi+7306]
	mov QWORD PTR [rdi+2376], rax
	mov rax, QWORD PTR [rdi+7314]
	mov QWORD PTR [rdi+2384], rax
	mov rax, QWORD PTR [rdi+7322]
	mov QWORD PTR [rdi+2392], rax
	mov rax, QWORD PTR [rdi+7330]
	mov QWORD PTR [rdi+2400], rax
	mov rax, QWORD PTR [rdi+7338]
	mov QWORD PTR [rdi+2408], rax
	mov rax, QWORD PTR [rdi+7346]
	mov QWORD PTR [rdi+2416], rax
	mov rax, QWORD PTR [rdi+7354]
	mov QWORD PTR [rdi+2424], rax
	mov rax, QWORD PTR [rdi+7362]
	mov QWORD PTR [rdi+2432], rax
	mov rax, QWORD PTR [rdi+7370]
	mov QWORD PTR [rdi+2440], rax
	mov rax, QWORD PTR [rdi+7378]
	mov QWORD PTR [rdi+2448], rax
	mov rax, QWORD PTR [rdi+7386]
	mov QWORD PTR [rdi+2456], rax
	mov rax, QWORD PTR [rdi+7394]
	mov QWORD PTR [rdi+2464], rax
	mov rax, QWORD PTR [rdi+7402]
	mov QWORD PTR [rdi+2472], rax
	mov rax, QWORD PTR [rdi+7410]
	mov QWORD PTR [rdi+2480], rax
	mov rax, QWORD PTR [rdi+7418]
	mov QWORD PTR [rdi+2488], rax
	mov rax, QWORD PTR [rdi+7426]
	mov QWORD PTR [rdi+2496], rax
	mov rax, QWORD PTR [rdi+7434]
	mov QWORD PTR [rdi+2504], rax
	mov rax, QWORD PTR [rdi+7442]
	mov QWORD PTR [rdi+2512], rax
	mov rax, QWORD PTR [rdi+7450]
	mov QWORD PTR [rdi+2520], rax
	mov rax, QWORD PTR [rdi+7458]
	mov QWORD PTR [rdi+2528], rax
	mov rax, QWORD PTR [rdi+7466]
	mov QWORD PTR [rdi+2536], rax
	mov rax, QWORD PTR [rdi+7474]
	mov QWORD PTR [rdi+2544], rax
	mov rax, QWORD PTR [rdi+7482]
	mov QWORD PTR [rdi+2552], rax
	mov rax, QWORD PTR [rdi+7490]
	mov QWORD PTR [rdi+2560], rax
	mov rax, QWORD PTR [rdi+7498]
	mov QWORD PTR [rdi+2568], rax
	mov rax, QWORD PTR [rdi+7506]
	mov QWORD PTR [rdi+2576], rax
	mov rax, QWORD PTR [rdi+7514]
	mov QWORD PTR [rdi+2584], rax
	mov rax, QWORD PTR [rdi+7522]
	mov QWORD PTR [rdi+2592], rax
	mov rax, QWORD PTR [rdi+7530]
	mov QWORD PTR [rdi+2600], rax
	mov rax, QWORD PTR [rdi+7538]
	mov QWORD PTR [rdi+2608], rax
	mov rax, QWORD PTR [rdi+7546]
	mov QWORD PTR [rdi+2616], rax
	mov rax, QWORD PTR [rdi+7171]
	mov QWORD PTR [rdi+2624], rax
	mov rax, QWORD PTR [rdi+7179]
	mov QWORD PTR [rdi+2632], rax
	mov rax, QWORD PTR [rdi+7187]
	mov QWORD PTR [rdi+2640], rax
	mov rax, QWORD PTR [rdi+7195]
	mov QWORD PTR [rdi+2648], rax
	mov rax, QWORD PTR [rdi+7203]
	mov QWORD PTR [rdi+2656], rax
	mov rax, QWORD PTR [rdi+7211]
	mov QWORD PTR [rdi+2664], rax
	mov rax, QWORD PTR [rdi+7219]
	mov QWORD PTR [rdi+2672], rax
	mov rax, QWORD PTR [rdi+7227]
	mov QWORD PTR [rdi+2680], rax
	mov rax, QWORD PTR [rdi+7235]
	mov QWORD PTR [rdi+2688], rax
	mov rax, QWORD PTR [rdi+7243]
	mov QWORD PTR [rdi+2696], rax
	mov rax, QWORD PTR [rdi+7251]
	mov QWORD PTR [rdi+2704], rax
	mov rax, QWORD PTR [rdi+7259]
	mov QWORD PTR [rdi+2712], rax
	mov rax, QWORD PTR [rdi+7267]
	mov QWORD PTR [rdi+2720], rax
	mov rax, QWORD PTR [rdi+7275]
	mov QWORD PTR [rdi+2728], rax
	mov rax, QWORD PTR [rdi+7283]
	mov QWORD PTR [rdi+2736], rax
	mov rax, QWORD PTR [rdi+7291]
	mov QWORD PTR [rdi+2744], rax
	mov rax, QWORD PTR [rdi+7299]
	mov QWORD PTR [rdi+2752], rax
	mov rax, QWORD PTR [rdi+7307]
	mov QWORD PTR [rdi+2760], rax
	mov rax, QWORD PTR [rdi+7315]
	mov QWORD PTR [rdi+2768], rax
	mov rax, QWORD PTR [rdi+7323]
	mov QWORD PTR [rdi+2776], rax
	mov rax, QWORD PTR [rdi+7331]
	mov QWORD PTR [rdi+2784], rax
	mov rax, QWORD PTR [rdi+7339]
	mov QWORD PTR [rdi+2792], rax
	mov rax, QWORD PTR [rdi+7347]
	mov QWORD PTR [rdi+2800], rax
	mov rax, QWORD PTR [rdi+7355]
	mov QWORD PTR [rdi+2808], rax
	mov rax, QWORD PTR [rdi+7363]
	mov QWORD PTR [rdi+2816], rax
	mov rax, QWORD PTR [rdi+7371]
	mov QWORD PTR [rdi+2824], rax
	mov rax, QWORD PTR [rdi+7379]
	mov QWORD PTR [rdi+2832], rax
	mov rax, QWORD PTR [rdi+7387]
	mov QWORD PTR [rdi+2840], rax
	mov rax, QWORD PTR [rdi+7395]
	mov QWORD PTR [rdi+2848], rax
	mov rax, QWORD PTR [rdi+7403]
	mov QWORD PTR [rdi+2856], rax
	mov rax, QWORD PTR [rdi+7411]
	mov QWORD PTR [rdi+2864], rax
	mov rax, QWORD PTR [rdi+7419]
	mov QWORD PTR [rdi+2872], rax
	mov rax, QWORD PTR [rdi+7427]
	mov QWORD PTR [rdi+2880], rax
	mov rax, QWORD PTR [rdi+7435]
	mov QWORD PTR [rdi+2888], rax
	mov rax, QWORD PTR [rdi+7443]
	mov QWORD PTR [rdi+2896], rax
	mov rax, QWORD PTR [rdi+7451]
	mov QWORD PTR [rdi+2904], rax
	mov rax, QWORD PTR [rdi+7459]
	mov QWORD PTR [rdi+2912], rax
	mov rax, QWORD PTR [rdi+7467]
	mov QWORD PTR [rdi+2920], rax
	mov rax, QWORD PTR [rdi+7475]
	mov QWORD PTR [rdi+2928], rax
	mov rax, QWORD PTR [rdi+7483]
	mov QWORD PTR [rdi+2936], rax
	mov rax, QWORD PTR [rdi+7491]
	mov QWORD PTR [rdi+2944], rax
	mov rax, QWORD PTR [rdi+7499]
	mov QWORD PTR [rdi+2952], rax
	mov rax, QWORD PTR [rdi+7507]
	mov QWORD PTR [rdi+2960], rax
	mov rax, QWORD PTR [rdi+7515]
	mov QWORD PTR [rdi+2968], rax
	mov rax, QWORD PTR [rdi+7523]
	mov QWORD PTR [rdi+2976], rax
	mov rax, QWORD PTR [rdi+7531]
	mov QWORD PTR [rdi+2984], rax
	mov rax, QWORD PTR [rdi+7539]
	mov QWORD PTR [rdi+2992], rax
	mov rax, QWORD PTR [rdi+7547]
	mov QWORD PTR [rdi+3000], rax
	movabs rax, 281341832724486
	mov QWORD PTR [rdi+7680], rax
	movabs rax, 281474974154751
	mov QWORD PTR [rdi+7688], rax
	movabs rax, 281466386776043
	mov QWORD PTR [rdi+7696], rax
	movabs rax, 281474976448511
	mov QWORD PTR [rdi+7704], rax
	movabs rax, 281462091808762
	mov QWORD PTR [rdi+7712], rax
	mov eax, 196607
	mov QWORD PTR [rdi+7720], rax
	movabs rax, 85899345932
	mov QWORD PTR [rdi+7728], rax
	mov eax, 1310720
	mov QWORD PTR [rdi+7736], rax
	movabs rax, 4611756387171549184
	mov QWORD PTR [rdi+3296], rax
	mov QWORD PTR [rdi+3304], rax
	mov QWORD PTR [rdi+3312], rax
	mov QWORD PTR [rdi+3320], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+3328], rax
	mov QWORD PTR [rdi+3336], rax
	mov QWORD PTR [rdi+3344], rax
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 4611615649683177472
	mov QWORD PTR [rdi+3360], rax
	mov QWORD PTR [rdi+3368], rax
	mov QWORD PTR [rdi+3376], rax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	mov QWORD PTR [rdi+3400], rax
	mov QWORD PTR [rdi+3408], rax
	mov QWORD PTR [rdi+3416], rax
	xor eax, eax
	mov QWORD PTR [rdi+3424], rax
	mov QWORD PTR [rdi+3432], rax
	mov rax, -1
	mov QWORD PTR [rdi+3440], rax
	xor eax, eax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3456], rax
	mov QWORD PTR [rdi+3464], rax
	mov rax, -1
	mov QWORD PTR [rdi+3472], rax
	mov QWORD PTR [rdi+3480], rax
	xor eax, eax
	mov QWORD PTR [rdi+3488], rax
	mov QWORD PTR [rdi+3496], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+3504], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+3512], rax
	movabs rax, -9187342138168278912
	mov QWORD PTR [rdi+3520], rax
	movabs rax, -9187333307715518336
	mov QWORD PTR [rdi+3528], rax
	mov r10, rdi
	add r10, 3296
	movabs rax, 2251834173423608
	mov QWORD PTR [rdi+3600], rax
	mov QWORD PTR [rdi+3608], rax
	mov QWORD PTR [rdi+3616], rax
	mov QWORD PTR [rdi+3624], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3632], rax
	mov QWORD PTR [rdi+3640], rax
	mov QWORD PTR [rdi+3648], rax
	mov QWORD PTR [rdi+3656], rax
	movabs rax, 2251765453946864
	mov QWORD PTR [rdi+3664], rax
	mov QWORD PTR [rdi+3672], rax
	mov QWORD PTR [rdi+3680], rax
	mov QWORD PTR [rdi+3688], rax
	xor eax, eax
	mov QWORD PTR [rdi+3696], rax
	mov QWORD PTR [rdi+3704], rax
	mov QWORD PTR [rdi+3712], rax
	mov QWORD PTR [rdi+3720], rax
	mov QWORD PTR [rdi+3728], rax
	mov QWORD PTR [rdi+3736], rax
	mov QWORD PTR [rdi+3744], rax
	mov QWORD PTR [rdi+3752], rax
	mov eax, 1
	mov QWORD PTR [rdi+8112], rax
	xor eax, eax
	mov QWORD PTR [rdi+8120], rax
	mov QWORD PTR [rdi+8128], rax
	mov QWORD PTR [rdi+8136], rax
	mov QWORD PTR [rdi+8144], rax
	mov QWORD PTR [rdi+8152], rax
	mov QWORD PTR [rdi+8160], rax
	mov QWORD PTR [rdi+8168], rax
	xor ebx, ebx
	xor ebp, ebp
	call {vg_p384_hcomb_sel_ifma}
	mov QWORD PTR [rdi+3704], r9
	mov r13, r12
	add rbx, 16
	call {vg_p384_hcomb_sel2_ifma}
	mov QWORD PTR [rdi+3736], r9
	sub rbx, 16
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm7
	add rbx, 1
	call {vg_p384_hcomb_sel_ifma}
	mov QWORD PTR [rdi+3704], r9
	mov r13, r12
	add rbx, 16
	call {vg_p384_hcomb_sel2_ifma}
	mov QWORD PTR [rdi+3736], r9
	sub rbx, 16
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm7
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5632]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm0, zmm16, zmm31, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm1, zmm16, zmm31, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm2, zmm16, zmm31, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm3, zmm16, zmm31, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm4, zmm16, zmm31, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm5, zmm16, zmm31, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm6, zmm16, zmm31, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
	vpermq zmm16, zmm16, 16
	vpternlogq zmm7, zmm16, zmm31, 216
	vpbroadcastq ymm8, QWORD PTR [rdi+8112]
	vinserti64x4 zmm8, zmm8, ymm8, 1
	vpbroadcastq ymm9, QWORD PTR [rdi+8120]
	vinserti64x4 zmm9, zmm9, ymm9, 1
	vpbroadcastq ymm10, QWORD PTR [rdi+8128]
	vinserti64x4 zmm10, zmm10, ymm10, 1
	vpbroadcastq ymm11, QWORD PTR [rdi+8136]
	vinserti64x4 zmm11, zmm11, ymm11, 1
	vpbroadcastq ymm12, QWORD PTR [rdi+8144]
	vinserti64x4 zmm12, zmm12, ymm12, 1
	vpbroadcastq ymm13, QWORD PTR [rdi+8152]
	vinserti64x4 zmm13, zmm13, ymm13, 1
	vpbroadcastq ymm14, QWORD PTR [rdi+8160]
	vinserti64x4 zmm14, zmm14, ymm14, 1
	vpbroadcastq ymm15, QWORD PTR [rdi+8168]
	vinserti64x4 zmm15, zmm15, ymm15, 1
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+176]
	vpermq zmm16, zmm0, 21
	vpsubq zmm16, zmm16, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm16
	vpternlogq zmm0, zmm8, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm0
	vpermq zmm16, zmm1, 21
	vpsubq zmm16, zmm16, zmm1
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm16
	vpternlogq zmm1, zmm9, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm1
	vpermq zmm16, zmm2, 21
	vpsubq zmm16, zmm16, zmm2
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm16
	vpternlogq zmm2, zmm10, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm2
	vpermq zmm16, zmm3, 21
	vpsubq zmm16, zmm16, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm16
	vpternlogq zmm3, zmm11, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm3
	vpermq zmm16, zmm4, 21
	vpsubq zmm16, zmm16, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm16
	vpternlogq zmm4, zmm12, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm4
	vpermq zmm16, zmm5, 21
	vpsubq zmm16, zmm16, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm16
	vpternlogq zmm5, zmm13, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm5
	vpermq zmm16, zmm6, 21
	vpsubq zmm16, zmm16, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
	vpternlogq zmm6, zmm14, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm6
	vpermq zmm16, zmm7, 21
	vpsubq zmm16, zmm16, zmm7
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
	vpternlogq zmm7, zmm15, zmm31, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm7
	mov r15, r13
	mov r14, r12
	add rbx, 1
	call {vg_p384_hcomb_sel_ifma}
	mov QWORD PTR [rdi+3704], r9
	mov r13, r12
	add rbx, 16
	call {vg_p384_hcomb_sel2_ifma}
	mov QWORD PTR [rdi+3736], r9
	sub rbx, 17
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6400], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6464], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6528], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6592], zmm7
21:
22:
	mov QWORD PTR [r10+240], r15
	mov QWORD PTR [r10+248], r15
	mov QWORD PTR [r10+256], r15
	mov QWORD PTR [r10+264], r15
	mov QWORD PTR [r10+272], r14
	mov QWORD PTR [r10+280], r14
	mov QWORD PTR [r10+288], r14
	mov QWORD PTR [r10+296], r14
	add rbx, 1
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+6144]
	vpternlogq zmm0, zmm16, zmm29, 216
	vpternlogq zmm8, zmm16, zmm29, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+6208]
	vpternlogq zmm1, zmm16, zmm29, 216
	vpternlogq zmm9, zmm16, zmm29, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+6272]
	vpternlogq zmm2, zmm16, zmm29, 216
	vpternlogq zmm10, zmm16, zmm29, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+6336]
	vpternlogq zmm3, zmm16, zmm29, 216
	vpternlogq zmm11, zmm16, zmm29, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+6400]
	vpternlogq zmm4, zmm16, zmm29, 216
	vpternlogq zmm12, zmm16, zmm29, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5440]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+6464]
	vpternlogq zmm5, zmm16, zmm29, 216
	vpternlogq zmm13, zmm16, zmm29, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5504]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+6528]
	vpternlogq zmm6, zmm16, zmm29, 216
	vpternlogq zmm14, zmm16, zmm29, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5568]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+6592]
	vpternlogq zmm7, zmm16, zmm29, 216
	vpternlogq zmm15, zmm16, zmm29, 216
	call {vg_p384_mul8_ifma}
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm0
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm1
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm2
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm4
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm5
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm6
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm7
	mov r15, r13
	mov r14, r12
	cmp rbx, 15
	jae 23f
	add rbx, 1
	call {vg_p384_hcomb_sel_ifma}
	mov QWORD PTR [rdi+3704], r9
	mov r13, r12
	add rbx, 16
	call {vg_p384_hcomb_sel2_ifma}
	mov QWORD PTR [rdi+3736], r9
	sub rbx, 17
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6400], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6464], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6528], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6592], zmm7
23:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+152]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4096]
	vpermq zmm8, zmm0, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4608]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm0, zmm31, 216
	vmovdqa64 zmm0, zmm16
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4160]
	vpermq zmm9, zmm1, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm1, zmm31, 216
	vmovdqa64 zmm1, zmm16
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4224]
	vpermq zmm10, zmm2, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm2, zmm31, 216
	vmovdqa64 zmm2, zmm16
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4288]
	vpermq zmm11, zmm3, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm3, zmm31, 216
	vmovdqa64 zmm3, zmm16
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4352]
	vpermq zmm12, zmm4, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm4, zmm31, 216
	vmovdqa64 zmm4, zmm16
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4416]
	vpermq zmm13, zmm5, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5440]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm5, zmm31, 216
	vmovdqa64 zmm5, zmm16
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4480]
	vpermq zmm14, zmm6, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5504]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm6, zmm31, 216
	vmovdqa64 zmm6, zmm16
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+4544]
	vpermq zmm15, zmm7, 255
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpermq zmm16, zmm16, 48
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5568]
	vpternlogq zmm16, zmm17, zmm30, 216
	vpternlogq zmm16, zmm7, zmm31, 216
	vmovdqa64 zmm7, zmm16
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+128]
	vpermq zmm8, zmm0, 255
	vpaddq zmm16, zmm0, zmm0
	vpaddq zmm16, zmm16, zmm8
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4096]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm0, zmm16
	vpternlogq zmm8, zmm18, zmm30, 216
	vpternlogq zmm0, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4608]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5120]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm0, zmm16
	vpermq zmm9, zmm1, 255
	vpaddq zmm16, zmm1, zmm1
	vpaddq zmm16, zmm16, zmm9
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4160]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm1, zmm16
	vpternlogq zmm9, zmm18, zmm30, 216
	vpternlogq zmm1, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm1
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm1, zmm16
	vpermq zmm10, zmm2, 255
	vpaddq zmm16, zmm2, zmm2
	vpaddq zmm16, zmm16, zmm10
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4224]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm2, zmm16
	vpternlogq zmm10, zmm18, zmm30, 216
	vpternlogq zmm2, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm2
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm2, zmm16
	vpermq zmm11, zmm3, 255
	vpaddq zmm16, zmm3, zmm3
	vpaddq zmm16, zmm16, zmm11
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4288]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm3, zmm16
	vpternlogq zmm11, zmm18, zmm30, 216
	vpternlogq zmm3, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm3
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5312]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm3, zmm16
	vpermq zmm12, zmm4, 255
	vpaddq zmm16, zmm4, zmm4
	vpaddq zmm16, zmm16, zmm12
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4352]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm4, zmm16
	vpternlogq zmm12, zmm18, zmm30, 216
	vpternlogq zmm4, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm4
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5376]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm4, zmm16
	vpermq zmm13, zmm5, 255
	vpaddq zmm16, zmm5, zmm5
	vpaddq zmm16, zmm16, zmm13
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4416]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm5, zmm16
	vpternlogq zmm13, zmm18, zmm30, 216
	vpternlogq zmm5, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm5
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5440]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm5, zmm16
	vpermq zmm14, zmm6, 255
	vpaddq zmm16, zmm6, zmm6
	vpaddq zmm16, zmm16, zmm14
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4480]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm6, zmm16
	vpternlogq zmm14, zmm18, zmm30, 216
	vpternlogq zmm6, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm6
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5504]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm6, zmm16
	vpermq zmm15, zmm7, 255
	vpaddq zmm16, zmm7, zmm7
	vpaddq zmm16, zmm16, zmm15
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+4544]
	vpsubq zmm16, zmm17, zmm16
	vpsubq zmm18, zmm7, zmm16
	vpternlogq zmm15, zmm18, zmm30, 216
	vpternlogq zmm7, zmm16, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm7
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpermq zmm16, zmm16, 149
	vpternlogq zmm16, zmm17, zmm29, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5568]
	vpternlogq zmm16, zmm18, zmm30, 216
	vmovdqa64 zmm7, zmm16
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+144]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+240]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm0, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm0, 255
	vpsubq zmm18, zmm0, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4608]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm17
	vpternlogq zmm16, zmm0, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4096]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm1, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm1, 255
	vpsubq zmm18, zmm1, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4672]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm17
	vpternlogq zmm16, zmm1, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4160]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm2, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm2, 255
	vpsubq zmm18, zmm2, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4736]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm17
	vpternlogq zmm16, zmm2, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4224]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm3, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm3, 255
	vpsubq zmm18, zmm3, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4800]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm17
	vpternlogq zmm16, zmm3, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4288]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm4, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm4, 255
	vpsubq zmm18, zmm4, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4864]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm17
	vpternlogq zmm16, zmm4, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4352]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm5, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm5, 255
	vpsubq zmm18, zmm5, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4928]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm17
	vpternlogq zmm16, zmm5, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4416]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm6, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm6, 255
	vpsubq zmm18, zmm6, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4992]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm17
	vpternlogq zmm16, zmm6, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4480]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm16
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm17, zmm16
	vpternlogq zmm17, zmm7, zmm29, 216
	vpermq zmm17, zmm17, 161
	vpermq zmm18, zmm7, 255
	vpsubq zmm18, zmm7, zmm18
	vpternlogq zmm17, zmm18, zmm28, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
	vpternlogq zmm17, zmm18, zmm30, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm17
	vpternlogq zmm16, zmm7, zmm27, 216
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4544]
	vpternlogq zmm16, zmm18, zmm30, 216
	vpermq zmm16, zmm16, 21
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm16
	cmp rbx, 16
	jne 22b
	add rbp, 1
	cmp rbp, 1
	jne 24f
	mov rax, QWORD PTR [rdi+7168]
	mov QWORD PTR [rdi+2240], rax
	mov rax, QWORD PTR [rdi+7176]
	mov QWORD PTR [rdi+2248], rax
	mov rax, QWORD PTR [rdi+7184]
	mov QWORD PTR [rdi+2256], rax
	mov rax, QWORD PTR [rdi+7192]
	mov QWORD PTR [rdi+2264], rax
	mov rax, QWORD PTR [rdi+7200]
	mov QWORD PTR [rdi+2272], rax
	mov rax, QWORD PTR [rdi+7208]
	mov QWORD PTR [rdi+2280], rax
	mov rax, QWORD PTR [rdi+7216]
	mov QWORD PTR [rdi+2288], rax
	mov rax, QWORD PTR [rdi+7224]
	mov QWORD PTR [rdi+2296], rax
	mov rax, QWORD PTR [rdi+7232]
	mov QWORD PTR [rdi+2304], rax
	mov rax, QWORD PTR [rdi+7240]
	mov QWORD PTR [rdi+2312], rax
	mov rax, QWORD PTR [rdi+7248]
	mov QWORD PTR [rdi+2320], rax
	mov rax, QWORD PTR [rdi+7256]
	mov QWORD PTR [rdi+2328], rax
	mov rax, QWORD PTR [rdi+7264]
	mov QWORD PTR [rdi+2336], rax
	mov rax, QWORD PTR [rdi+7272]
	mov QWORD PTR [rdi+2344], rax
	mov rax, QWORD PTR [rdi+7280]
	mov QWORD PTR [rdi+2352], rax
	mov rax, QWORD PTR [rdi+7288]
	mov QWORD PTR [rdi+2360], rax
	mov rax, QWORD PTR [rdi+7296]
	mov QWORD PTR [rdi+2368], rax
	mov rax, QWORD PTR [rdi+7304]
	mov QWORD PTR [rdi+2376], rax
	mov rax, QWORD PTR [rdi+7312]
	mov QWORD PTR [rdi+2384], rax
	mov rax, QWORD PTR [rdi+7320]
	mov QWORD PTR [rdi+2392], rax
	mov rax, QWORD PTR [rdi+7328]
	mov QWORD PTR [rdi+2400], rax
	mov rax, QWORD PTR [rdi+7336]
	mov QWORD PTR [rdi+2408], rax
	mov rax, QWORD PTR [rdi+7344]
	mov QWORD PTR [rdi+2416], rax
	mov rax, QWORD PTR [rdi+7352]
	mov QWORD PTR [rdi+2424], rax
	mov rax, QWORD PTR [rdi+7360]
	mov QWORD PTR [rdi+2432], rax
	mov rax, QWORD PTR [rdi+7368]
	mov QWORD PTR [rdi+2440], rax
	mov rax, QWORD PTR [rdi+7376]
	mov QWORD PTR [rdi+2448], rax
	mov rax, QWORD PTR [rdi+7384]
	mov QWORD PTR [rdi+2456], rax
	mov rax, QWORD PTR [rdi+7392]
	mov QWORD PTR [rdi+2464], rax
	mov rax, QWORD PTR [rdi+7400]
	mov QWORD PTR [rdi+2472], rax
	mov rax, QWORD PTR [rdi+7408]
	mov QWORD PTR [rdi+2480], rax
	mov rax, QWORD PTR [rdi+7416]
	mov QWORD PTR [rdi+2488], rax
	mov rax, QWORD PTR [rdi+7424]
	mov QWORD PTR [rdi+2496], rax
	mov rax, QWORD PTR [rdi+7432]
	mov QWORD PTR [rdi+2504], rax
	mov rax, QWORD PTR [rdi+7440]
	mov QWORD PTR [rdi+2512], rax
	mov rax, QWORD PTR [rdi+7448]
	mov QWORD PTR [rdi+2520], rax
	mov rax, QWORD PTR [rdi+7456]
	mov QWORD PTR [rdi+2528], rax
	mov rax, QWORD PTR [rdi+7464]
	mov QWORD PTR [rdi+2536], rax
	mov rax, QWORD PTR [rdi+7472]
	mov QWORD PTR [rdi+2544], rax
	mov rax, QWORD PTR [rdi+7480]
	mov QWORD PTR [rdi+2552], rax
	mov rax, QWORD PTR [rdi+7488]
	mov QWORD PTR [rdi+2560], rax
	mov rax, QWORD PTR [rdi+7496]
	mov QWORD PTR [rdi+2568], rax
	mov rax, QWORD PTR [rdi+7504]
	mov QWORD PTR [rdi+2576], rax
	mov rax, QWORD PTR [rdi+7512]
	mov QWORD PTR [rdi+2584], rax
	mov rax, QWORD PTR [rdi+7520]
	mov QWORD PTR [rdi+2592], rax
	mov rax, QWORD PTR [rdi+7528]
	mov QWORD PTR [rdi+2600], rax
	mov rax, QWORD PTR [rdi+7536]
	mov QWORD PTR [rdi+2608], rax
	mov rax, QWORD PTR [rdi+7544]
	mov QWORD PTR [rdi+2616], rax
	mov rax, QWORD PTR [rdi+7169]
	mov QWORD PTR [rdi+2624], rax
	mov rax, QWORD PTR [rdi+7177]
	mov QWORD PTR [rdi+2632], rax
	mov rax, QWORD PTR [rdi+7185]
	mov QWORD PTR [rdi+2640], rax
	mov rax, QWORD PTR [rdi+7193]
	mov QWORD PTR [rdi+2648], rax
	mov rax, QWORD PTR [rdi+7201]
	mov QWORD PTR [rdi+2656], rax
	mov rax, QWORD PTR [rdi+7209]
	mov QWORD PTR [rdi+2664], rax
	mov rax, QWORD PTR [rdi+7217]
	mov QWORD PTR [rdi+2672], rax
	mov rax, QWORD PTR [rdi+7225]
	mov QWORD PTR [rdi+2680], rax
	mov rax, QWORD PTR [rdi+7233]
	mov QWORD PTR [rdi+2688], rax
	mov rax, QWORD PTR [rdi+7241]
	mov QWORD PTR [rdi+2696], rax
	mov rax, QWORD PTR [rdi+7249]
	mov QWORD PTR [rdi+2704], rax
	mov rax, QWORD PTR [rdi+7257]
	mov QWORD PTR [rdi+2712], rax
	mov rax, QWORD PTR [rdi+7265]
	mov QWORD PTR [rdi+2720], rax
	mov rax, QWORD PTR [rdi+7273]
	mov QWORD PTR [rdi+2728], rax
	mov rax, QWORD PTR [rdi+7281]
	mov QWORD PTR [rdi+2736], rax
	mov rax, QWORD PTR [rdi+7289]
	mov QWORD PTR [rdi+2744], rax
	mov rax, QWORD PTR [rdi+7297]
	mov QWORD PTR [rdi+2752], rax
	mov rax, QWORD PTR [rdi+7305]
	mov QWORD PTR [rdi+2760], rax
	mov rax, QWORD PTR [rdi+7313]
	mov QWORD PTR [rdi+2768], rax
	mov rax, QWORD PTR [rdi+7321]
	mov QWORD PTR [rdi+2776], rax
	mov rax, QWORD PTR [rdi+7329]
	mov QWORD PTR [rdi+2784], rax
	mov rax, QWORD PTR [rdi+7337]
	mov QWORD PTR [rdi+2792], rax
	mov rax, QWORD PTR [rdi+7345]
	mov QWORD PTR [rdi+2800], rax
	mov rax, QWORD PTR [rdi+7353]
	mov QWORD PTR [rdi+2808], rax
	mov rax, QWORD PTR [rdi+7361]
	mov QWORD PTR [rdi+2816], rax
	mov rax, QWORD PTR [rdi+7369]
	mov QWORD PTR [rdi+2824], rax
	mov rax, QWORD PTR [rdi+7377]
	mov QWORD PTR [rdi+2832], rax
	mov rax, QWORD PTR [rdi+7385]
	mov QWORD PTR [rdi+2840], rax
	mov rax, QWORD PTR [rdi+7393]
	mov QWORD PTR [rdi+2848], rax
	mov rax, QWORD PTR [rdi+7401]
	mov QWORD PTR [rdi+2856], rax
	mov rax, QWORD PTR [rdi+7409]
	mov QWORD PTR [rdi+2864], rax
	mov rax, QWORD PTR [rdi+7417]
	mov QWORD PTR [rdi+2872], rax
	mov rax, QWORD PTR [rdi+7425]
	mov QWORD PTR [rdi+2880], rax
	mov rax, QWORD PTR [rdi+7433]
	mov QWORD PTR [rdi+2888], rax
	mov rax, QWORD PTR [rdi+7441]
	mov QWORD PTR [rdi+2896], rax
	mov rax, QWORD PTR [rdi+7449]
	mov QWORD PTR [rdi+2904], rax
	mov rax, QWORD PTR [rdi+7457]
	mov QWORD PTR [rdi+2912], rax
	mov rax, QWORD PTR [rdi+7465]
	mov QWORD PTR [rdi+2920], rax
	mov rax, QWORD PTR [rdi+7473]
	mov QWORD PTR [rdi+2928], rax
	mov rax, QWORD PTR [rdi+7481]
	mov QWORD PTR [rdi+2936], rax
	mov rax, QWORD PTR [rdi+7489]
	mov QWORD PTR [rdi+2944], rax
	mov rax, QWORD PTR [rdi+7497]
	mov QWORD PTR [rdi+2952], rax
	mov rax, QWORD PTR [rdi+7505]
	mov QWORD PTR [rdi+2960], rax
	mov rax, QWORD PTR [rdi+7513]
	mov QWORD PTR [rdi+2968], rax
	mov rax, QWORD PTR [rdi+7521]
	mov QWORD PTR [rdi+2976], rax
	mov rax, QWORD PTR [rdi+7529]
	mov QWORD PTR [rdi+2984], rax
	mov rax, QWORD PTR [rdi+7537]
	mov QWORD PTR [rdi+2992], rax
	mov rax, QWORD PTR [rdi+7545]
	mov QWORD PTR [rdi+3000], rax
	mov ebx, 0
	call {vg_p384_hcomb_sel_ifma}
	mov QWORD PTR [rdi+3704], r9
	mov r13, r12
	add rbx, 16
	call {vg_p384_hcomb_sel2_ifma}
	mov QWORD PTR [rdi+3736], r9
	sub rbx, 16
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm7
	mov r15, r13
	mov r14, r12
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4608]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm0, zmm16, 64
	vpternlogq zmm0, zmm17, zmm31, 216
	vpternlogq zmm0, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4096]
	vpermq zmm8, zmm22, 64
	vpternlogq zmm8, zmm17, zmm31, 216
	vpternlogq zmm8, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4672]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm1, zmm16, 64
	vpternlogq zmm1, zmm17, zmm31, 216
	vpternlogq zmm1, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4160]
	vpermq zmm9, zmm22, 64
	vpternlogq zmm9, zmm17, zmm31, 216
	vpternlogq zmm9, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4736]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm2, zmm16, 64
	vpternlogq zmm2, zmm17, zmm31, 216
	vpternlogq zmm2, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4224]
	vpermq zmm10, zmm22, 64
	vpternlogq zmm10, zmm17, zmm31, 216
	vpternlogq zmm10, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4800]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm3, zmm16, 64
	vpternlogq zmm3, zmm17, zmm31, 216
	vpternlogq zmm3, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4288]
	vpermq zmm11, zmm22, 64
	vpternlogq zmm11, zmm17, zmm31, 216
	vpternlogq zmm11, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4864]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm4, zmm16, 64
	vpternlogq zmm4, zmm17, zmm31, 216
	vpternlogq zmm4, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4352]
	vpermq zmm12, zmm22, 64
	vpternlogq zmm12, zmm17, zmm31, 216
	vpternlogq zmm12, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4928]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm5, zmm16, 64
	vpternlogq zmm5, zmm17, zmm31, 216
	vpternlogq zmm5, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4416]
	vpermq zmm13, zmm22, 64
	vpternlogq zmm13, zmm17, zmm31, 216
	vpternlogq zmm13, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm6, zmm16, 64
	vpternlogq zmm6, zmm17, zmm31, 216
	vpternlogq zmm6, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4480]
	vpermq zmm14, zmm22, 64
	vpternlogq zmm14, zmm17, zmm31, 216
	vpternlogq zmm14, zmm21, zmm30, 216
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+5056]
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm17, zmm17, 170
	vpermq zmm18, zmm16, 255
	vpermq zmm19, zmm16, 0
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm21, zmm18, zmm19
	vpermq zmm7, zmm16, 64
	vpternlogq zmm7, zmm17, zmm31, 216
	vpternlogq zmm7, zmm20, zmm30, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4544]
	vpermq zmm15, zmm22, 64
	vpternlogq zmm15, zmm17, zmm31, 216
	vpternlogq zmm15, zmm21, zmm30, 216
	call {vg_p384_mul8_ifma}
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm0
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm1
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm2
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm3
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm4
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm5
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm6
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm7
	add rbx, 1
	call {vg_p384_hcomb_sel_ifma}
	mov QWORD PTR [rdi+3704], r9
	mov r13, r12
	add rbx, 16
	call {vg_p384_hcomb_sel2_ifma}
	mov QWORD PTR [rdi+3736], r9
	sub rbx, 17
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+3696]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
	vpbroadcastq ymm0, QWORD PTR [rdi+3136]
	vpbroadcastq ymm16, QWORD PTR [rdi+3008]
	vinserti64x4 zmm0, zmm0, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3184]
	vpbroadcastq ymm18, QWORD PTR [rdi+3056]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm0, zmm17, zmm29, 216
	vpandq zmm0, zmm0, QWORD PTR [r10+96]{1to8}
	vpxorq zmm0, zmm0, zmm30
	vpsubq zmm0, zmm0, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6144], zmm0
	vpbroadcastq ymm1, QWORD PTR [rdi+3142]
	vpbroadcastq ymm16, QWORD PTR [rdi+3014]
	vinserti64x4 zmm1, zmm1, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3190]
	vpbroadcastq ymm18, QWORD PTR [rdi+3062]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm1, zmm17, zmm29, 216
	vpandq zmm1, zmm1, QWORD PTR [r10+96]{1to8}
	vpxorq zmm1, zmm1, zmm30
	vpsubq zmm1, zmm1, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6208], zmm1
	vpbroadcastq ymm2, QWORD PTR [rdi+3148]
	vpbroadcastq ymm16, QWORD PTR [rdi+3020]
	vinserti64x4 zmm2, zmm2, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3196]
	vpbroadcastq ymm18, QWORD PTR [rdi+3068]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm2, zmm17, zmm29, 216
	vpandq zmm2, zmm2, QWORD PTR [r10+96]{1to8}
	vpxorq zmm2, zmm2, zmm30
	vpsubq zmm2, zmm2, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6272], zmm2
	vpbroadcastq ymm3, QWORD PTR [rdi+3154]
	vpbroadcastq ymm16, QWORD PTR [rdi+3026]
	vinserti64x4 zmm3, zmm3, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3202]
	vpbroadcastq ymm18, QWORD PTR [rdi+3074]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm3, zmm17, zmm29, 216
	vpandq zmm3, zmm3, QWORD PTR [r10+96]{1to8}
	vpxorq zmm3, zmm3, zmm30
	vpsubq zmm3, zmm3, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6336], zmm3
	vpbroadcastq ymm4, QWORD PTR [rdi+3160]
	vpbroadcastq ymm16, QWORD PTR [rdi+3032]
	vinserti64x4 zmm4, zmm4, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3208]
	vpbroadcastq ymm18, QWORD PTR [rdi+3080]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm4, zmm17, zmm29, 216
	vpandq zmm4, zmm4, QWORD PTR [r10+96]{1to8}
	vpxorq zmm4, zmm4, zmm30
	vpsubq zmm4, zmm4, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6400], zmm4
	vpbroadcastq ymm5, QWORD PTR [rdi+3166]
	vpbroadcastq ymm16, QWORD PTR [rdi+3038]
	vinserti64x4 zmm5, zmm5, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3214]
	vpbroadcastq ymm18, QWORD PTR [rdi+3086]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm5, zmm17, zmm29, 216
	vpandq zmm5, zmm5, QWORD PTR [r10+96]{1to8}
	vpxorq zmm5, zmm5, zmm30
	vpsubq zmm5, zmm5, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6464], zmm5
	vpbroadcastq ymm6, QWORD PTR [rdi+3172]
	vpbroadcastq ymm16, QWORD PTR [rdi+3044]
	vinserti64x4 zmm6, zmm6, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3220]
	vpbroadcastq ymm18, QWORD PTR [rdi+3092]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm6, zmm17, zmm29, 216
	vpandq zmm6, zmm6, QWORD PTR [r10+96]{1to8}
	vpxorq zmm6, zmm6, zmm30
	vpsubq zmm6, zmm6, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6528], zmm6
	vpbroadcastq ymm7, QWORD PTR [rdi+3176]
	vpbroadcastq ymm16, QWORD PTR [rdi+3048]
	vinserti64x4 zmm7, zmm7, ymm16, 1
	vpbroadcastq ymm17, QWORD PTR [rdi+3224]
	vpbroadcastq ymm18, QWORD PTR [rdi+3096]
	vinserti64x4 zmm17, zmm17, ymm18, 1
	vpternlogq zmm7, zmm17, zmm29, 216
	vpsrlq zmm7, zmm7, 16
	vpxorq zmm7, zmm7, zmm30
	vpsubq zmm7, zmm7, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+6592], zmm7
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+5632]
	vpermq zmm16, zmm0, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm8, zmm0, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4608]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm0, zmm18, 15
	vpternlogq zmm0, zmm19, zmm31, 216
	vpternlogq zmm0, zmm16, zmm28, 216
	vpternlogq zmm8, zmm16, zmm28, 216
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+5696]
	vpermq zmm16, zmm1, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm9, zmm1, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4672]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm1, zmm18, 15
	vpternlogq zmm1, zmm19, zmm31, 216
	vpternlogq zmm1, zmm16, zmm28, 216
	vpternlogq zmm9, zmm16, zmm28, 216
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+5760]
	vpermq zmm16, zmm2, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm10, zmm2, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4736]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm2, zmm18, 15
	vpternlogq zmm2, zmm19, zmm31, 216
	vpternlogq zmm2, zmm16, zmm28, 216
	vpternlogq zmm10, zmm16, zmm28, 216
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+5824]
	vpermq zmm16, zmm3, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm11, zmm3, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4800]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm3, zmm18, 15
	vpternlogq zmm3, zmm19, zmm31, 216
	vpternlogq zmm3, zmm16, zmm28, 216
	vpternlogq zmm11, zmm16, zmm28, 216
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+5888]
	vpermq zmm16, zmm4, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm12, zmm4, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4864]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm4, zmm18, 15
	vpternlogq zmm4, zmm19, zmm31, 216
	vpternlogq zmm4, zmm16, zmm28, 216
	vpternlogq zmm12, zmm16, zmm28, 216
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+5952]
	vpermq zmm16, zmm5, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm13, zmm5, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4928]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm5, zmm18, 15
	vpternlogq zmm5, zmm19, zmm31, 216
	vpternlogq zmm5, zmm16, zmm28, 216
	vpternlogq zmm13, zmm16, zmm28, 216
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+6016]
	vpermq zmm16, zmm6, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm14, zmm6, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4992]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm6, zmm18, 15
	vpternlogq zmm6, zmm19, zmm31, 216
	vpternlogq zmm6, zmm16, zmm28, 216
	vpternlogq zmm14, zmm16, zmm28, 216
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+6080]
	vpermq zmm16, zmm7, 85
	vpaddq zmm17, zmm16, zmm16
	vpaddq zmm16, zmm17, zmm16
	vpermq zmm15, zmm7, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
	vpaddq zmm19, zmm18, zmm18
	vpermq zmm19, zmm19, 170
	vpermq zmm7, zmm18, 15
	vpternlogq zmm7, zmm19, zmm31, 216
	vpternlogq zmm7, zmm16, zmm28, 216
	vpternlogq zmm15, zmm16, zmm28, 216
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm0
	vpermq zmm16, zmm0, 85
	vpermq zmm17, zmm0, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm0, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm18
	vpermq zmm0, zmm0, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5632]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm0, zmm21, zmm29, 216
	vpternlogq zmm0, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4608]
	vpermq zmm8, zmm22, 169
	vpternlogq zmm8, zmm16, zmm29, 216
	vpternlogq zmm8, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm1
	vpermq zmm16, zmm1, 85
	vpermq zmm17, zmm1, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm1, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm18
	vpermq zmm1, zmm1, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5696]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm1, zmm21, zmm29, 216
	vpternlogq zmm1, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4672]
	vpermq zmm9, zmm22, 169
	vpternlogq zmm9, zmm16, zmm29, 216
	vpternlogq zmm9, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm2
	vpermq zmm16, zmm2, 85
	vpermq zmm17, zmm2, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm2, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm18
	vpermq zmm2, zmm2, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5760]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm2, zmm21, zmm29, 216
	vpternlogq zmm2, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4736]
	vpermq zmm10, zmm22, 169
	vpternlogq zmm10, zmm16, zmm29, 216
	vpternlogq zmm10, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm3
	vpermq zmm16, zmm3, 85
	vpermq zmm17, zmm3, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm3, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm18
	vpermq zmm3, zmm3, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5824]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm3, zmm21, zmm29, 216
	vpternlogq zmm3, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4800]
	vpermq zmm11, zmm22, 169
	vpternlogq zmm11, zmm16, zmm29, 216
	vpternlogq zmm11, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm4
	vpermq zmm16, zmm4, 85
	vpermq zmm17, zmm4, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm4, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm18
	vpermq zmm4, zmm4, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5888]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm4, zmm21, zmm29, 216
	vpternlogq zmm4, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4864]
	vpermq zmm12, zmm22, 169
	vpternlogq zmm12, zmm16, zmm29, 216
	vpternlogq zmm12, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm5
	vpermq zmm16, zmm5, 85
	vpermq zmm17, zmm5, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm5, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm18
	vpermq zmm5, zmm5, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5952]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm5, zmm21, zmm29, 216
	vpternlogq zmm5, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4928]
	vpermq zmm13, zmm22, 169
	vpternlogq zmm13, zmm16, zmm29, 216
	vpternlogq zmm13, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm6
	vpermq zmm16, zmm6, 85
	vpermq zmm17, zmm6, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm6, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm18
	vpermq zmm6, zmm6, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+6016]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm6, zmm21, zmm29, 216
	vpternlogq zmm6, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+4992]
	vpermq zmm14, zmm22, 169
	vpternlogq zmm14, zmm16, zmm29, 216
	vpternlogq zmm14, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm7
	vpermq zmm16, zmm7, 85
	vpermq zmm17, zmm7, 255
	vpaddq zmm18, zmm16, zmm16
	vpsubq zmm18, zmm17, zmm18
	vpsubq zmm16, zmm16, zmm18
	vpermq zmm19, zmm7, 170
	vpsubq zmm20, zmm18, zmm19
	vpaddq zmm19, zmm18, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm18
	vpermq zmm7, zmm7, 0
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+6080]
	vpermq zmm21, zmm21, 85
	vpaddq zmm22, zmm21, zmm21
	vpaddq zmm21, zmm22, zmm21
	vpternlogq zmm7, zmm21, zmm29, 216
	vpternlogq zmm7, zmm20, zmm28, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+5056]
	vpermq zmm15, zmm22, 169
	vpternlogq zmm15, zmm16, zmm29, 216
	vpternlogq zmm15, zmm19, zmm28, 216
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vmovdqu64 ZMMWORD PTR [rdi+6656], zmm0
	vpermq zmm16, zmm0, 170
	vpermq zmm17, zmm0, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm0, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+5632]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5120]
	vmovdqa64 zmm0, zmm17
	vpternlogq zmm0, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm0, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm0, zmm21, zmm28, 216
	vmovdqa64 zmm8, zmm17
	vpternlogq zmm8, zmm18, zmm30, 216
	vpternlogq zmm8, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5632], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6720], zmm1
	vpermq zmm16, zmm1, 170
	vpermq zmm17, zmm1, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm1, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+5696]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5184]
	vmovdqa64 zmm1, zmm17
	vpternlogq zmm1, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm1, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm1, zmm21, zmm28, 216
	vmovdqa64 zmm9, zmm17
	vpternlogq zmm9, zmm18, zmm30, 216
	vpternlogq zmm9, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5696], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6784], zmm2
	vpermq zmm16, zmm2, 170
	vpermq zmm17, zmm2, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm2, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+5760]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5248]
	vmovdqa64 zmm2, zmm17
	vpternlogq zmm2, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm2, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm2, zmm21, zmm28, 216
	vmovdqa64 zmm10, zmm17
	vpternlogq zmm10, zmm18, zmm30, 216
	vpternlogq zmm10, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5760], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6848], zmm3
	vpermq zmm16, zmm3, 170
	vpermq zmm17, zmm3, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm3, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+5824]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5312]
	vmovdqa64 zmm3, zmm17
	vpternlogq zmm3, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm3, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm3, zmm21, zmm28, 216
	vmovdqa64 zmm11, zmm17
	vpternlogq zmm11, zmm18, zmm30, 216
	vpternlogq zmm11, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5824], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6912], zmm4
	vpermq zmm16, zmm4, 170
	vpermq zmm17, zmm4, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm4, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+5888]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5376]
	vmovdqa64 zmm4, zmm17
	vpternlogq zmm4, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm4, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm4, zmm21, zmm28, 216
	vmovdqa64 zmm12, zmm17
	vpternlogq zmm12, zmm18, zmm30, 216
	vpternlogq zmm12, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5888], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+6976], zmm5
	vpermq zmm16, zmm5, 170
	vpermq zmm17, zmm5, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm5, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+5952]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5440]
	vmovdqa64 zmm5, zmm17
	vpternlogq zmm5, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm5, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm5, zmm21, zmm28, 216
	vmovdqa64 zmm13, zmm17
	vpternlogq zmm13, zmm18, zmm30, 216
	vpternlogq zmm13, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+5952], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+7040], zmm6
	vpermq zmm16, zmm6, 170
	vpermq zmm17, zmm6, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm6, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+6016]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5504]
	vmovdqa64 zmm6, zmm17
	vpternlogq zmm6, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm6, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm6, zmm21, zmm28, 216
	vmovdqa64 zmm14, zmm17
	vpternlogq zmm14, zmm18, zmm30, 216
	vpternlogq zmm14, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+6016], zmm21
	vmovdqu64 ZMMWORD PTR [rdi+7104], zmm7
	vpermq zmm16, zmm7, 170
	vpermq zmm17, zmm7, 85
	vpsubq zmm16, zmm16, zmm17
	vpaddq zmm17, zmm16, zmm16
	vpermq zmm18, zmm7, 255
	vpaddq zmm19, zmm18, zmm18
	vpaddq zmm18, zmm19, zmm18
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+6080]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+5568]
	vmovdqa64 zmm7, zmm17
	vpternlogq zmm7, zmm18, zmm30, 216
	vpermq zmm21, zmm19, 0
	vpternlogq zmm7, zmm21, zmm29, 216
	vpermq zmm21, zmm20, 0
	vpternlogq zmm7, zmm21, zmm28, 216
	vmovdqa64 zmm15, zmm17
	vpternlogq zmm15, zmm18, zmm30, 216
	vpternlogq zmm15, zmm19, zmm27, 216
	vmovdqa64 zmm21, zmm17
	vpternlogq zmm21, zmm18, zmm30, 216
	vpternlogq zmm21, zmm16, zmm29, 216
	vmovdqu64 ZMMWORD PTR [rdi+6080], zmm21
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm0
	vpermq zmm8, zmm0, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4096]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5632]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5120]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm0, 170
	vmovdqa64 zmm0, zmm16
	vpternlogq zmm0, zmm17, zmm31, 216
	vpternlogq zmm0, zmm18, zmm29, 216
	vpternlogq zmm0, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm1
	vpermq zmm9, zmm1, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4160]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5696]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm1, 170
	vmovdqa64 zmm1, zmm16
	vpternlogq zmm1, zmm17, zmm31, 216
	vpternlogq zmm1, zmm18, zmm29, 216
	vpternlogq zmm1, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm2
	vpermq zmm10, zmm2, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4224]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5760]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm2, 170
	vmovdqa64 zmm2, zmm16
	vpternlogq zmm2, zmm17, zmm31, 216
	vpternlogq zmm2, zmm18, zmm29, 216
	vpternlogq zmm2, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm3
	vpermq zmm11, zmm3, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4288]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5824]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5312]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm3, 170
	vmovdqa64 zmm3, zmm16
	vpternlogq zmm3, zmm17, zmm31, 216
	vpternlogq zmm3, zmm18, zmm29, 216
	vpternlogq zmm3, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm4
	vpermq zmm12, zmm4, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4352]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5888]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5376]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm4, 170
	vmovdqa64 zmm4, zmm16
	vpternlogq zmm4, zmm17, zmm31, 216
	vpternlogq zmm4, zmm18, zmm29, 216
	vpternlogq zmm4, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm5
	vpermq zmm13, zmm5, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4416]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5952]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5440]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm5, 170
	vmovdqa64 zmm5, zmm16
	vpternlogq zmm5, zmm17, zmm31, 216
	vpternlogq zmm5, zmm18, zmm29, 216
	vpternlogq zmm5, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm6
	vpermq zmm14, zmm6, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4480]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+6016]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5504]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm6, 170
	vmovdqa64 zmm6, zmm16
	vpternlogq zmm6, zmm17, zmm31, 216
	vpternlogq zmm6, zmm18, zmm29, 216
	vpternlogq zmm6, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm7
	vpermq zmm15, zmm7, 0
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4544]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+6080]
	vpermq zmm17, zmm17, 0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5568]
	vpermq zmm18, zmm18, 170
	vpermq zmm19, zmm7, 170
	vmovdqa64 zmm7, zmm16
	vpternlogq zmm7, zmm17, zmm31, 216
	vpternlogq zmm7, zmm18, zmm29, 216
	vpternlogq zmm7, zmm19, zmm28, 216
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm0
	vpermq zmm16, zmm0, 0
	vpermq zmm17, zmm0, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4608]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4096], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5632]
	vmovdqa64 zmm0, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm0, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6656]
	vpermq zmm8, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm8, zmm22, zmm30, 216
	vpternlogq zmm8, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm8, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm1
	vpermq zmm16, zmm1, 0
	vpermq zmm17, zmm1, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4672]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4160], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5696]
	vmovdqa64 zmm1, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm1, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6720]
	vpermq zmm9, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm9, zmm22, zmm30, 216
	vpternlogq zmm9, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm9, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm2
	vpermq zmm16, zmm2, 0
	vpermq zmm17, zmm2, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4736]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4224], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5760]
	vmovdqa64 zmm2, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm2, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6784]
	vpermq zmm10, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm10, zmm22, zmm30, 216
	vpternlogq zmm10, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm10, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm3
	vpermq zmm16, zmm3, 0
	vpermq zmm17, zmm3, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4800]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4288], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5824]
	vmovdqa64 zmm3, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm3, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6848]
	vpermq zmm11, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm11, zmm22, zmm30, 216
	vpternlogq zmm11, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm11, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm4
	vpermq zmm16, zmm4, 0
	vpermq zmm17, zmm4, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4864]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4352], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5888]
	vmovdqa64 zmm4, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm4, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6912]
	vpermq zmm12, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm12, zmm22, zmm30, 216
	vpternlogq zmm12, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm12, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm5
	vpermq zmm16, zmm5, 0
	vpermq zmm17, zmm5, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4928]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4416], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+5952]
	vmovdqa64 zmm5, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm5, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+6976]
	vpermq zmm13, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm13, zmm22, zmm30, 216
	vpternlogq zmm13, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm13, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm6
	vpermq zmm16, zmm6, 0
	vpermq zmm17, zmm6, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+4992]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4480], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+6016]
	vmovdqa64 zmm6, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm6, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7040]
	vpermq zmm14, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm14, zmm22, zmm30, 216
	vpternlogq zmm14, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm14, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm7
	vpermq zmm16, zmm7, 0
	vpermq zmm17, zmm7, 85
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
	vpermq zmm19, zmm18, 85
	vpaddq zmm20, zmm17, zmm17
	vpsubq zmm20, zmm19, zmm20
	vpsubq zmm17, zmm17, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+4544], zmm20
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+6080]
	vmovdqa64 zmm7, zmm16
	vpermq zmm22, zmm21, 85
	vpternlogq zmm7, zmm22, zmm29, 216
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+7104]
	vpermq zmm15, zmm22, 0
	vpermq zmm22, zmm21, 170
	vpternlogq zmm15, zmm22, zmm30, 216
	vpternlogq zmm15, zmm17, zmm29, 216
	vpermq zmm22, zmm18, 255
	vpternlogq zmm15, zmm22, zmm28, 216
	call {vg_p384_mul8_ifma}
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+144]
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+136]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+128]
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+152]
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpermq zmm16, zmm0, 170
	vpermq zmm17, zmm0, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4096]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm0, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4608], zmm20
	vpermq zmm21, zmm0, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm21
	vpermq zmm16, zmm1, 170
	vpermq zmm17, zmm1, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4160]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm1, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4672], zmm20
	vpermq zmm21, zmm1, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm21
	vpermq zmm16, zmm2, 170
	vpermq zmm17, zmm2, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4224]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm2, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm20
	vpermq zmm21, zmm2, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm21
	vpermq zmm16, zmm3, 170
	vpermq zmm17, zmm3, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5312]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4288]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm3, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm20
	vpermq zmm21, zmm3, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm21
	vpermq zmm16, zmm4, 170
	vpermq zmm17, zmm4, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5376]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4352]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm4, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm20
	vpermq zmm21, zmm4, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm21
	vpermq zmm16, zmm5, 170
	vpermq zmm17, zmm5, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5440]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4416]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm5, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm20
	vpermq zmm21, zmm5, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm21
	vpermq zmm16, zmm6, 170
	vpermq zmm17, zmm6, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5504]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4480]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm6, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm20
	vpermq zmm21, zmm6, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5504], zmm21
	vpermq zmm16, zmm7, 170
	vpermq zmm17, zmm7, 85
	vpsubq zmm16, zmm16, zmm17
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5568]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4544]
	vpermq zmm20, zmm18, 170
	vpermq zmm21, zmm7, 0
	vpternlogq zmm20, zmm21, zmm30, 216
	vpternlogq zmm20, zmm16, zmm29, 216
	vpternlogq zmm20, zmm19, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm20
	vpermq zmm21, zmm7, 255
	vpsubq zmm21, zmm21, zmm16
	vpermq zmm22, zmm18, 255
	vpsubq zmm22, zmm22, zmm19
	vpternlogq zmm21, zmm22, zmm28, 216
	vmovdqu64 ZMMWORD PTR [rdi+5568], zmm21
24:
	cmp rbp, 2
	jne 21b
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+4608]
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+4672]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm7, ZMMWORD PTR [rdi+5056]
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vextracti64x4 YMMWORD PTR [rdi+2752], zmm0, 1
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vextracti64x4 YMMWORD PTR [rdi+2784], zmm1, 1
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vextracti64x4 YMMWORD PTR [rdi+2816], zmm2, 1
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vextracti64x4 YMMWORD PTR [rdi+2848], zmm3, 1
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vextracti64x4 YMMWORD PTR [rdi+2880], zmm4, 1
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vextracti64x4 YMMWORD PTR [rdi+2912], zmm5, 1
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vextracti64x4 YMMWORD PTR [rdi+2944], zmm6, 1
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vextracti64x4 YMMWORD PTR [rdi+2976], zmm7, 1
	vpbroadcastq ymm8, QWORD PTR [rdi+8112]
	vpbroadcastq ymm9, QWORD PTR [rdi+8120]
	vpbroadcastq ymm10, QWORD PTR [rdi+8128]
	vpbroadcastq ymm11, QWORD PTR [rdi+8136]
	vpbroadcastq ymm12, QWORD PTR [rdi+8144]
	vpbroadcastq ymm13, QWORD PTR [rdi+8152]
	vpbroadcastq ymm14, QWORD PTR [rdi+8160]
	vpbroadcastq ymm15, QWORD PTR [rdi+8168]
	vmovdqu64 ymm31, YMMWORD PTR [r10+136]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
	vpaddq ymm16, ymm0, ymm0
	vpermq ymm16, ymm16, 170
	vpternlogq ymm0, ymm16, ymm31, 216
	vpternlogq ymm8, ymm16, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
	vpaddq ymm16, ymm1, ymm1
	vpermq ymm16, ymm16, 170
	vpternlogq ymm1, ymm16, ymm31, 216
	vpternlogq ymm9, ymm16, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
	vpaddq ymm16, ymm2, ymm2
	vpermq ymm16, ymm16, 170
	vpternlogq ymm2, ymm16, ymm31, 216
	vpternlogq ymm10, ymm16, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
	vpaddq ymm16, ymm3, ymm3
	vpermq ymm16, ymm16, 170
	vpternlogq ymm3, ymm16, ymm31, 216
	vpternlogq ymm11, ymm16, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
	vpaddq ymm16, ymm4, ymm4
	vpermq ymm16, ymm16, 170
	vpternlogq ymm4, ymm16, ymm31, 216
	vpternlogq ymm12, ymm16, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
	vpaddq ymm16, ymm5, ymm5
	vpermq ymm16, ymm16, 170
	vpternlogq ymm5, ymm16, ymm31, 216
	vpternlogq ymm13, ymm16, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
	vpaddq ymm16, ymm6, ymm6
	vpermq ymm16, ymm16, 170
	vpternlogq ymm6, ymm16, ymm31, 216
	vpternlogq ymm14, ymm16, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
	vpaddq ymm16, ymm7, ymm7
	vpermq ymm16, ymm16, 170
	vpternlogq ymm7, ymm16, ymm31, 216
	vpternlogq ymm15, ymm16, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+128]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm0, 0
	vpermq ymm8, ymm0, 85
	vpermq ymm0, ymm16, 255
	vpsubq ymm18, ymm0, ymm17
	vpaddq ymm17, ymm0, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm0, ymm18, ymm29, 216
	vpternlogq ymm0, ymm19, ymm30, 216
	vpternlogq ymm0, ymm8, ymm31, 216
	vpternlogq ymm8, ymm17, ymm29, 216
	vpternlogq ymm8, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm1, 0
	vpermq ymm9, ymm1, 85
	vpermq ymm1, ymm16, 255
	vpsubq ymm18, ymm1, ymm17
	vpaddq ymm17, ymm1, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm1, ymm18, ymm29, 216
	vpternlogq ymm1, ymm19, ymm30, 216
	vpternlogq ymm1, ymm9, ymm31, 216
	vpternlogq ymm9, ymm17, ymm29, 216
	vpternlogq ymm9, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm2, 0
	vpermq ymm10, ymm2, 85
	vpermq ymm2, ymm16, 255
	vpsubq ymm18, ymm2, ymm17
	vpaddq ymm17, ymm2, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm2, ymm18, ymm29, 216
	vpternlogq ymm2, ymm19, ymm30, 216
	vpternlogq ymm2, ymm10, ymm31, 216
	vpternlogq ymm10, ymm17, ymm29, 216
	vpternlogq ymm10, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm3, 0
	vpermq ymm11, ymm3, 85
	vpermq ymm3, ymm16, 255
	vpsubq ymm18, ymm3, ymm17
	vpaddq ymm17, ymm3, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm3, ymm18, ymm29, 216
	vpternlogq ymm3, ymm19, ymm30, 216
	vpternlogq ymm3, ymm11, ymm31, 216
	vpternlogq ymm11, ymm17, ymm29, 216
	vpternlogq ymm11, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm4, 0
	vpermq ymm12, ymm4, 85
	vpermq ymm4, ymm16, 255
	vpsubq ymm18, ymm4, ymm17
	vpaddq ymm17, ymm4, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm4, ymm18, ymm29, 216
	vpternlogq ymm4, ymm19, ymm30, 216
	vpternlogq ymm4, ymm12, ymm31, 216
	vpternlogq ymm12, ymm17, ymm29, 216
	vpternlogq ymm12, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm5, 0
	vpermq ymm13, ymm5, 85
	vpermq ymm5, ymm16, 255
	vpsubq ymm18, ymm5, ymm17
	vpaddq ymm17, ymm5, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm5, ymm18, ymm29, 216
	vpternlogq ymm5, ymm19, ymm30, 216
	vpternlogq ymm5, ymm13, ymm31, 216
	vpternlogq ymm13, ymm17, ymm29, 216
	vpternlogq ymm13, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm6, 0
	vpermq ymm14, ymm6, 85
	vpermq ymm6, ymm16, 255
	vpsubq ymm18, ymm6, ymm17
	vpaddq ymm17, ymm6, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm6, ymm18, ymm29, 216
	vpternlogq ymm6, ymm19, ymm30, 216
	vpternlogq ymm6, ymm14, ymm31, 216
	vpternlogq ymm14, ymm17, ymm29, 216
	vpternlogq ymm14, ymm20, ymm31, 216
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm7, 0
	vpermq ymm15, ymm7, 85
	vpermq ymm7, ymm16, 255
	vpsubq ymm18, ymm7, ymm17
	vpaddq ymm17, ymm7, ymm17
	vpaddq ymm19, ymm16, ymm16
	vpermq ymm20, ymm16, 0
	vpternlogq ymm7, ymm18, ymm29, 216
	vpternlogq ymm7, ymm19, ymm30, 216
	vpternlogq ymm7, ymm15, ymm31, 216
	vpternlogq ymm15, ymm17, ymm29, 216
	vpternlogq ymm15, ymm20, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpaddq ymm17, ymm0, ymm0
	vpaddq ymm17, ymm17, ymm0
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm17
	vpermq ymm0, ymm0, 170
	vpternlogq ymm0, ymm17, ymm29, 216
	vmovdqa64 ymm8, ymm17
	vpternlogq ymm8, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpaddq ymm17, ymm1, ymm1
	vpaddq ymm17, ymm17, ymm1
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm17
	vpermq ymm1, ymm1, 170
	vpternlogq ymm1, ymm17, ymm29, 216
	vmovdqa64 ymm9, ymm17
	vpternlogq ymm9, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpaddq ymm17, ymm2, ymm2
	vpaddq ymm17, ymm17, ymm2
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm17
	vpermq ymm2, ymm2, 170
	vpternlogq ymm2, ymm17, ymm29, 216
	vmovdqa64 ymm10, ymm17
	vpternlogq ymm10, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpaddq ymm17, ymm3, ymm3
	vpaddq ymm17, ymm17, ymm3
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm17
	vpermq ymm3, ymm3, 170
	vpternlogq ymm3, ymm17, ymm29, 216
	vmovdqa64 ymm11, ymm17
	vpternlogq ymm11, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpaddq ymm17, ymm4, ymm4
	vpaddq ymm17, ymm17, ymm4
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm17
	vpermq ymm4, ymm4, 170
	vpternlogq ymm4, ymm17, ymm29, 216
	vmovdqa64 ymm12, ymm17
	vpternlogq ymm12, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpaddq ymm17, ymm5, ymm5
	vpaddq ymm17, ymm17, ymm5
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm17
	vpermq ymm5, ymm5, 170
	vpternlogq ymm5, ymm17, ymm29, 216
	vmovdqa64 ymm13, ymm17
	vpternlogq ymm13, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpaddq ymm17, ymm6, ymm6
	vpaddq ymm17, ymm17, ymm6
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm17
	vpermq ymm6, ymm6, 170
	vpternlogq ymm6, ymm17, ymm29, 216
	vmovdqa64 ymm14, ymm17
	vpternlogq ymm14, ymm16, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpaddq ymm17, ymm7, ymm7
	vpaddq ymm17, ymm17, ymm7
	vpermq ymm17, ymm17, 0
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm17
	vpermq ymm7, ymm7, 170
	vpternlogq ymm7, ymm17, ymm29, 216
	vmovdqa64 ymm15, ymm17
	vpternlogq ymm15, ymm16, ymm30, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+152]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm0, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm0, ymm18, ymm30, 216
	vpternlogq ymm0, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 0
	vmovdqa64 ymm8, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm1, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm1, ymm18, ymm30, 216
	vpternlogq ymm1, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 0
	vmovdqa64 ymm9, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm2, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm2, ymm18, ymm30, 216
	vpternlogq ymm2, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 0
	vmovdqa64 ymm10, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm3, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm3, ymm18, ymm30, 216
	vpternlogq ymm3, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 0
	vmovdqa64 ymm11, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm4, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm4, ymm18, ymm30, 216
	vpternlogq ymm4, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 0
	vmovdqa64 ymm12, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm5, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm5, ymm18, ymm30, 216
	vpternlogq ymm5, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 0
	vmovdqa64 ymm13, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm6, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm6, ymm18, ymm30, 216
	vpternlogq ymm6, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 0
	vmovdqa64 ymm14, ymm19
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vpermq ymm20, ymm16, 255
	vpermq ymm16, ymm16, 85
	vpermq ymm17, ymm7, 0
	vpaddq ymm18, ymm16, ymm16
	vpsubq ymm18, ymm17, ymm18
	vpsubq ymm19, ymm16, ymm18
	vpternlogq ymm7, ymm18, ymm30, 216
	vpternlogq ymm7, ymm20, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 0
	vmovdqa64 ymm15, ymm19
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm0, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm1, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm2, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm3, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm4, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm5, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm6, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm7, 0
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
	vpermq ymm8, ymm16, 68
	vpermq ymm17, ymm0, 68
	vpternlogq ymm8, ymm17, ymm31, 216
	vpermq ymm0, ymm0, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm0, ymm16, ymm31, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
	vpermq ymm9, ymm16, 68
	vpermq ymm17, ymm1, 68
	vpternlogq ymm9, ymm17, ymm31, 216
	vpermq ymm1, ymm1, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm1, ymm16, ymm31, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
	vpermq ymm10, ymm16, 68
	vpermq ymm17, ymm2, 68
	vpternlogq ymm10, ymm17, ymm31, 216
	vpermq ymm2, ymm2, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm2, ymm16, ymm31, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
	vpermq ymm11, ymm16, 68
	vpermq ymm17, ymm3, 68
	vpternlogq ymm11, ymm17, ymm31, 216
	vpermq ymm3, ymm3, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm3, ymm16, ymm31, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
	vpermq ymm12, ymm16, 68
	vpermq ymm17, ymm4, 68
	vpternlogq ymm12, ymm17, ymm31, 216
	vpermq ymm4, ymm4, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm4, ymm16, ymm31, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
	vpermq ymm13, ymm16, 68
	vpermq ymm17, ymm5, 68
	vpternlogq ymm13, ymm17, ymm31, 216
	vpermq ymm5, ymm5, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm5, ymm16, ymm31, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
	vpermq ymm14, ymm16, 68
	vpermq ymm17, ymm6, 68
	vpternlogq ymm14, ymm17, ymm31, 216
	vpermq ymm6, ymm6, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm6, ymm16, ymm31, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
	vpermq ymm15, ymm16, 68
	vpermq ymm17, ymm7, 68
	vpternlogq ymm15, ymm17, ymm31, 216
	vpermq ymm7, ymm7, 187
	vpermq ymm16, ymm16, 187
	vpternlogq ymm7, ymm16, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vpermq ymm16, ymm0, 238
	vpsubq ymm0, ymm16, ymm0
	vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm8, ymm0
	vpternlogq ymm8, ymm17, ymm31, 216
	vpternlogq ymm0, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vpermq ymm16, ymm1, 238
	vpsubq ymm1, ymm16, ymm1
	vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm9, ymm1
	vpternlogq ymm9, ymm17, ymm31, 216
	vpternlogq ymm1, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vpermq ymm16, ymm2, 238
	vpsubq ymm2, ymm16, ymm2
	vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm10, ymm2
	vpternlogq ymm10, ymm17, ymm31, 216
	vpternlogq ymm2, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vpermq ymm16, ymm3, 238
	vpsubq ymm3, ymm16, ymm3
	vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm11, ymm3
	vpternlogq ymm11, ymm17, ymm31, 216
	vpternlogq ymm3, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vpermq ymm16, ymm4, 238
	vpsubq ymm4, ymm16, ymm4
	vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm12, ymm4
	vpternlogq ymm12, ymm17, ymm31, 216
	vpternlogq ymm4, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vpermq ymm16, ymm5, 238
	vpsubq ymm5, ymm16, ymm5
	vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm13, ymm5
	vpternlogq ymm13, ymm17, ymm31, 216
	vpternlogq ymm5, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vpermq ymm16, ymm6, 238
	vpsubq ymm6, ymm16, ymm6
	vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm14, ymm6
	vpternlogq ymm14, ymm17, ymm31, 216
	vpternlogq ymm6, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vpermq ymm16, ymm7, 238
	vpsubq ymm7, ymm16, ymm7
	vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm16, 68
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm17, ymm17, 68
	vmovdqa64 ymm15, ymm7
	vpternlogq ymm15, ymm17, ymm31, 216
	vpternlogq ymm7, ymm16, ymm31, 216
	call {vg_p384_mul4_ifma}
	vpbroadcastq ymm8, QWORD PTR [rdi+7680]
	vpbroadcastq ymm9, QWORD PTR [rdi+7688]
	vpbroadcastq ymm10, QWORD PTR [rdi+7696]
	vpbroadcastq ymm11, QWORD PTR [rdi+7704]
	vpbroadcastq ymm12, QWORD PTR [rdi+7712]
	vpbroadcastq ymm13, QWORD PTR [rdi+7720]
	vpbroadcastq ymm14, QWORD PTR [rdi+7728]
	vpbroadcastq ymm15, QWORD PTR [rdi+7736]
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
	vpermq ymm16, ymm0, 0
	vpternlogq ymm16, ymm8, ymm30, 216
	vmovdqa64 ymm8, ymm16
	vpermq ymm0, ymm0, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
	vpternlogq ymm0, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm0, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
	vpermq ymm16, ymm1, 0
	vpternlogq ymm16, ymm9, ymm30, 216
	vmovdqa64 ymm9, ymm16
	vpermq ymm1, ymm1, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
	vpternlogq ymm1, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm1, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
	vpermq ymm16, ymm2, 0
	vpternlogq ymm16, ymm10, ymm30, 216
	vmovdqa64 ymm10, ymm16
	vpermq ymm2, ymm2, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
	vpternlogq ymm2, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm2, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
	vpermq ymm16, ymm3, 0
	vpternlogq ymm16, ymm11, ymm30, 216
	vmovdqa64 ymm11, ymm16
	vpermq ymm3, ymm3, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
	vpternlogq ymm3, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm3, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
	vpermq ymm16, ymm4, 0
	vpternlogq ymm16, ymm12, ymm30, 216
	vmovdqa64 ymm12, ymm16
	vpermq ymm4, ymm4, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
	vpternlogq ymm4, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm4, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
	vpermq ymm16, ymm5, 0
	vpternlogq ymm16, ymm13, ymm30, 216
	vmovdqa64 ymm13, ymm16
	vpermq ymm5, ymm5, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
	vpternlogq ymm5, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm5, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
	vpermq ymm16, ymm6, 0
	vpternlogq ymm16, ymm14, ymm30, 216
	vmovdqa64 ymm14, ymm16
	vpermq ymm6, ymm6, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
	vpternlogq ymm6, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm6, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
	vpermq ymm16, ymm7, 0
	vpternlogq ymm16, ymm15, ymm30, 216
	vmovdqa64 ymm15, ymm16
	vpermq ymm7, ymm7, 170
	vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
	vpternlogq ymm7, ymm16, ymm29, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
	vpermq ymm17, ymm17, 0
	vpternlogq ymm7, ymm17, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm28, YMMWORD PTR [r10+152]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2496]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm0, 85
	vpermq ymm17, ymm0, 170
	vpermq ymm8, ymm0, 0
	vpsubq ymm16, ymm16, ymm8
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm8, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm8, ymm19, ymm28, 216
	vpternlogq ymm0, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
	vpermq ymm0, ymm0, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
	vpternlogq ymm0, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm0, ymm17, ymm31, 216
	vpternlogq ymm0, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2528]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm1, 85
	vpermq ymm17, ymm1, 170
	vpermq ymm9, ymm1, 0
	vpsubq ymm16, ymm16, ymm9
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm9, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm9, ymm19, ymm28, 216
	vpternlogq ymm1, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
	vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
	vpermq ymm1, ymm1, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
	vpternlogq ymm1, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm1, ymm17, ymm31, 216
	vpternlogq ymm1, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2560]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm2, 85
	vpermq ymm17, ymm2, 170
	vpermq ymm10, ymm2, 0
	vpsubq ymm16, ymm16, ymm10
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm10, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm10, ymm19, ymm28, 216
	vpternlogq ymm2, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
	vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
	vpermq ymm2, ymm2, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
	vpternlogq ymm2, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm2, ymm17, ymm31, 216
	vpternlogq ymm2, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm3, 85
	vpermq ymm17, ymm3, 170
	vpermq ymm11, ymm3, 0
	vpsubq ymm16, ymm16, ymm11
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm11, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm11, ymm19, ymm28, 216
	vpternlogq ymm3, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
	vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
	vpermq ymm3, ymm3, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
	vpternlogq ymm3, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm3, ymm17, ymm31, 216
	vpternlogq ymm3, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2624]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm4, 85
	vpermq ymm17, ymm4, 170
	vpermq ymm12, ymm4, 0
	vpsubq ymm16, ymm16, ymm12
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm12, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm12, ymm19, ymm28, 216
	vpternlogq ymm4, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
	vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
	vpermq ymm4, ymm4, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
	vpternlogq ymm4, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm4, ymm17, ymm31, 216
	vpternlogq ymm4, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2656]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm5, 85
	vpermq ymm17, ymm5, 170
	vpermq ymm13, ymm5, 0
	vpsubq ymm16, ymm16, ymm13
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm13, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm13, ymm19, ymm28, 216
	vpternlogq ymm5, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
	vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
	vpermq ymm5, ymm5, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm5, ymm17, ymm31, 216
	vpternlogq ymm5, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2688]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpermq ymm14, ymm6, 0
	vpsubq ymm16, ymm16, ymm14
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm14, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm14, ymm19, ymm28, 216
	vpternlogq ymm6, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
	vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
	vpermq ymm6, ymm6, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
	vpternlogq ymm6, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm6, ymm17, ymm31, 216
	vpternlogq ymm6, ymm18, ymm28, 216
	vmovdqu64 ymm19, YMMWORD PTR [rdi+2720]
	vpermq ymm16, ymm19, 85
	vpermq ymm18, ymm7, 85
	vpermq ymm17, ymm7, 170
	vpermq ymm15, ymm7, 0
	vpsubq ymm16, ymm16, ymm15
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm16, ymm16, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm15, ymm17, ymm29, 216
	vpermq ymm19, ymm19, 0
	vpternlogq ymm15, ymm19, ymm28, 216
	vpternlogq ymm7, ymm16, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
	vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
	vpermq ymm7, ymm7, 85
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
	vpternlogq ymm7, ymm16, ymm30, 216
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
	vpermq ymm17, ymm17, 255
	vpternlogq ymm7, ymm17, ymm31, 216
	vpternlogq ymm7, ymm18, ymm28, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+144]
	vmovdqu64 ymm30, YMMWORD PTR [r10+136]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpermq ymm18, ymm0, 255
	vpermq ymm16, ymm0, 0
	vpsubq ymm16, ymm16, ymm0
	vpermq ymm8, ymm0, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
	vpermq ymm0, ymm17, 255
	vpternlogq ymm8, ymm0, ymm30, 216
	vpternlogq ymm0, ymm17, ymm29, 216
	vpternlogq ymm0, ymm16, ymm30, 216
	vpternlogq ymm0, ymm18, ymm31, 216
	vpermq ymm18, ymm1, 255
	vpermq ymm16, ymm1, 0
	vpsubq ymm16, ymm16, ymm1
	vpermq ymm9, ymm1, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
	vpermq ymm1, ymm17, 255
	vpternlogq ymm9, ymm1, ymm30, 216
	vpternlogq ymm1, ymm17, ymm29, 216
	vpternlogq ymm1, ymm16, ymm30, 216
	vpternlogq ymm1, ymm18, ymm31, 216
	vpermq ymm18, ymm2, 255
	vpermq ymm16, ymm2, 0
	vpsubq ymm16, ymm16, ymm2
	vpermq ymm10, ymm2, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
	vpermq ymm2, ymm17, 255
	vpternlogq ymm10, ymm2, ymm30, 216
	vpternlogq ymm2, ymm17, ymm29, 216
	vpternlogq ymm2, ymm16, ymm30, 216
	vpternlogq ymm2, ymm18, ymm31, 216
	vpermq ymm18, ymm3, 255
	vpermq ymm16, ymm3, 0
	vpsubq ymm16, ymm16, ymm3
	vpermq ymm11, ymm3, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
	vpermq ymm3, ymm17, 255
	vpternlogq ymm11, ymm3, ymm30, 216
	vpternlogq ymm3, ymm17, ymm29, 216
	vpternlogq ymm3, ymm16, ymm30, 216
	vpternlogq ymm3, ymm18, ymm31, 216
	vpermq ymm18, ymm4, 255
	vpermq ymm16, ymm4, 0
	vpsubq ymm16, ymm16, ymm4
	vpermq ymm12, ymm4, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
	vpermq ymm4, ymm17, 255
	vpternlogq ymm12, ymm4, ymm30, 216
	vpternlogq ymm4, ymm17, ymm29, 216
	vpternlogq ymm4, ymm16, ymm30, 216
	vpternlogq ymm4, ymm18, ymm31, 216
	vpermq ymm18, ymm5, 255
	vpermq ymm16, ymm5, 0
	vpsubq ymm16, ymm16, ymm5
	vpermq ymm13, ymm5, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
	vpermq ymm5, ymm17, 255
	vpternlogq ymm13, ymm5, ymm30, 216
	vpternlogq ymm5, ymm17, ymm29, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vpternlogq ymm5, ymm18, ymm31, 216
	vpermq ymm18, ymm6, 255
	vpermq ymm16, ymm6, 0
	vpsubq ymm16, ymm16, ymm6
	vpermq ymm14, ymm6, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
	vpermq ymm6, ymm17, 255
	vpternlogq ymm14, ymm6, ymm30, 216
	vpternlogq ymm6, ymm17, ymm29, 216
	vpternlogq ymm6, ymm16, ymm30, 216
	vpternlogq ymm6, ymm18, ymm31, 216
	vpermq ymm18, ymm7, 255
	vpermq ymm16, ymm7, 0
	vpsubq ymm16, ymm16, ymm7
	vpermq ymm15, ymm7, 170
	vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
	vpermq ymm7, ymm17, 255
	vpternlogq ymm15, ymm7, ymm30, 216
	vpternlogq ymm7, ymm17, ymm29, 216
	vpternlogq ymm7, ymm16, ymm30, 216
	vpternlogq ymm7, ymm18, ymm31, 216
	call {vg_p384_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10]
	vpaddq ymm31, ymm0, ymm31
	vmovdqu64 ymm30, YMMWORD PTR [r10+32]
	vpaddq ymm30, ymm1, ymm30
	vmovdqu64 ymm29, YMMWORD PTR [r10+64]
	vpaddq ymm29, ymm2, ymm29
	vmovdqu64 ymm28, YMMWORD PTR [r10+32]
	vpaddq ymm28, ymm3, ymm28
	vmovdqu64 ymm27, YMMWORD PTR [r10+32]
	vpaddq ymm27, ymm4, ymm27
	vmovdqu64 ymm26, YMMWORD PTR [r10+32]
	vpaddq ymm26, ymm5, ymm26
	vmovdqu64 ymm25, YMMWORD PTR [r10+32]
	vpaddq ymm25, ymm6, ymm25
	vmovdqu64 ymm24, YMMWORD PTR [r10+32]
	vpaddq ymm24, ymm7, ymm24
	vpsrlq ymm23, ymm24, 48
	vpsllq ymm22, ymm23, 32
	vmovdqu64 ymm21, YMMWORD PTR [r10+96]
	vpandq ymm21, ymm24, ymm21
	vpsubq ymm31, ymm31, ymm22
	vpaddq ymm31, ymm31, ymm23
	vpaddq ymm29, ymm29, ymm22
	vpaddq ymm29, ymm29, ymm23
	vmovdqu64 ymm0, YMMWORD PTR [r10+96]
	vpandq ymm0, ymm31, ymm0
	vmovdqu64 ymm24, YMMWORD PTR [r10+96]
	vpandq ymm24, ymm30, ymm24
	vmovdqu64 ymm23, YMMWORD PTR [r10+96]
	vpandq ymm23, ymm29, ymm23
	vmovdqu64 ymm22, YMMWORD PTR [r10+96]
	vpandq ymm22, ymm28, ymm22
	vmovdqu64 ymm20, YMMWORD PTR [r10+96]
	vpandq ymm20, ymm27, ymm20
	vmovdqu64 ymm19, YMMWORD PTR [r10+96]
	vpandq ymm19, ymm26, ymm19
	vmovdqu64 ymm18, YMMWORD PTR [r10+96]
	vpandq ymm18, ymm25, ymm18
	vpsrlq ymm31, ymm31, 48
	vpsrlq ymm30, ymm30, 48
	vpsrlq ymm29, ymm29, 48
	vpsrlq ymm28, ymm28, 48
	vpsrlq ymm27, ymm27, 48
	vpsrlq ymm26, ymm26, 48
	vpsrlq ymm25, ymm25, 48
	vpaddq ymm1, ymm24, ymm31
	vpaddq ymm2, ymm23, ymm30
	vpaddq ymm3, ymm22, ymm29
	vpaddq ymm4, ymm20, ymm28
	vpaddq ymm5, ymm19, ymm27
	vpaddq ymm6, ymm18, ymm26
	vpaddq ymm7, ymm21, ymm25
	vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
	vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
	vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
	vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
	vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
	vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
	vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
	vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
	vzeroupper
	mov rax, QWORD PTR [rdi+3040]
	mov rcx, QWORD PTR [rdi+3104]
	mov rdx, QWORD PTR [rdi+3168]
	mov r14, QWORD PTR [rdi+3232]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], rax
	mov QWORD PTR [rdi+752], r9
	mov QWORD PTR [rdi+760], r10
	mov QWORD PTR [rdi+768], rdx
	mov QWORD PTR [rdi+776], r11
	mov r8, QWORD PTR [rdi+3008]
	mov r9, QWORD PTR [rdi+3072]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3136]
	mov r12, QWORD PTR [rdi+3200]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+736]
	adc r9, QWORD PTR [rdi+744]
	adc r10, QWORD PTR [rdi+752]
	adc r11, QWORD PTR [rdi+760]
	adc r12, QWORD PTR [rdi+768]
	adc r13, QWORD PTR [rdi+776]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+736], r8
	mov QWORD PTR [rdi+744], r9
	mov QWORD PTR [rdi+752], r10
	mov QWORD PTR [rdi+760], r11
	mov QWORD PTR [rdi+768], r12
	mov QWORD PTR [rdi+776], r13
	mov rax, QWORD PTR [rdi+3048]
	mov rcx, QWORD PTR [rdi+3112]
	mov rdx, QWORD PTR [rdi+3176]
	mov r14, QWORD PTR [rdi+3240]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], rax
	mov QWORD PTR [rdi+800], r9
	mov QWORD PTR [rdi+808], r10
	mov QWORD PTR [rdi+816], rdx
	mov QWORD PTR [rdi+824], r11
	mov r8, QWORD PTR [rdi+3016]
	mov r9, QWORD PTR [rdi+3080]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3144]
	mov r12, QWORD PTR [rdi+3208]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+784]
	adc r9, QWORD PTR [rdi+792]
	adc r10, QWORD PTR [rdi+800]
	adc r11, QWORD PTR [rdi+808]
	adc r12, QWORD PTR [rdi+816]
	adc r13, QWORD PTR [rdi+824]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+784], r8
	mov QWORD PTR [rdi+792], r9
	mov QWORD PTR [rdi+800], r10
	mov QWORD PTR [rdi+808], r11
	mov QWORD PTR [rdi+816], r12
	mov QWORD PTR [rdi+824], r13
	mov rax, QWORD PTR [rdi+3056]
	mov rcx, QWORD PTR [rdi+3120]
	mov rdx, QWORD PTR [rdi+3184]
	mov r14, QWORD PTR [rdi+3248]
	mov r8, rax
	shl r8, 48
	shr rax, 16
	mov r9, rcx
	shl r9, 16
	shr rcx, 48
	mov r10, rdx
	shl r10, 48
	or r10, rcx
	shr rdx, 16
	mov r11, r14
	shl r11, 16
	shr r14, 48
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], rax
	mov QWORD PTR [rdi+848], r9
	mov QWORD PTR [rdi+856], r10
	mov QWORD PTR [rdi+864], rdx
	mov QWORD PTR [rdi+872], r11
	mov r8, QWORD PTR [rdi+3024]
	mov r9, QWORD PTR [rdi+3088]
	mov r10, r9
	shl r9, 32
	shr r10, 32
	mov r11, QWORD PTR [rdi+3152]
	mov r12, QWORD PTR [rdi+3216]
	mov r13, r12
	shl r12, 32
	shr r13, 32
	add r8, QWORD PTR [rdi+832]
	adc r9, QWORD PTR [rdi+840]
	adc r10, QWORD PTR [rdi+848]
	adc r11, QWORD PTR [rdi+856]
	adc r12, QWORD PTR [rdi+864]
	adc r13, QWORD PTR [rdi+872]
	adc r14, 0
	sub r8, QWORD PTR [rdi+64]
	sbb r9, QWORD PTR [rdi+72]
	sbb r10, QWORD PTR [rdi+80]
	sbb r11, QWORD PTR [rdi+88]
	sbb r12, QWORD PTR [rdi+96]
	sbb r13, QWORD PTR [rdi+104]
	sbb r14, 0
	sbb rax, rax
	mov ecx, eax
	mov rdx, rax
	shl rdx, 32
	mov rbp, rax
	shl rbp, 1
	add r8, rcx
	adc r9, rdx
	adc r10, rbp
	adc r11, rax
	adc r12, rax
	adc r13, rax
	mov QWORD PTR [rdi+832], r8
	mov QWORD PTR [rdi+840], r9
	mov QWORD PTR [rdi+848], r10
	mov QWORD PTR [rdi+856], r11
	mov QWORD PTR [rdi+864], r12
	mov QWORD PTR [rdi+872], r13
	movabs rax, -8589934591
	mov QWORD PTR [rdi+880], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+888], rax
	movabs rax, -8589934592
	mov QWORD PTR [rdi+896], rax
	movabs rax, 8589934592
	mov QWORD PTR [rdi+904], rax
	mov eax, 1
	mov QWORD PTR [rdi+912], rax
	xor eax, eax
	mov QWORD PTR [rdi+920], rax
	mov r12, rsi
	mov esi, 832
	mov edx, 832
	mov ecx, 880
	call {vg_p384_mul_mod_p_adx}
	mov rsi, r12
	movabs rax, -6004057881994515149
	mov QWORD PTR [rdi+880], rax
	movabs rax, 5569629697143517994
	mov QWORD PTR [rdi+888], rax
	movabs rax, -3228152031437706037
	mov QWORD PTR [rdi+896], rax
	movabs rax, -6148914691236517206
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	xor eax, eax
	mov QWORD PTR [rdi+928], rax
	mov r8, QWORD PTR [rdi+880]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+880], r8
	mov r8, QWORD PTR [rdi+888]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+888], r8
	mov r8, QWORD PTR [rdi+896]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+896], r8
	mov r8, QWORD PTR [rdi+904]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+904], r8
	mov r8, QWORD PTR [rdi+912]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+912], r8
	mov r8, QWORD PTR [rdi+920]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+920], r8
	mov r8, QWORD PTR [rdi+928]
	adc r8, 0
	mov QWORD PTR [rdi+928], r8
	mov rax, QWORD PTR [rdi+880]
	or rax, QWORD PTR [rdi+888]
	or rax, QWORD PTR [rdi+896]
	or rax, QWORD PTR [rdi+904]
	or rax, QWORD PTR [rdi+912]
	or rax, QWORD PTR [rdi+920]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, -4712017146467790417
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 6597926542241086814
	mov QWORD PTR [rdi+1032], rax
	movabs rax, -1935563085145382929
	mov QWORD PTR [rdi+1040], rax
	movabs rax, 6447733277936512960
	mov QWORD PTR [rdi+1048], rax
	movabs rax, -5443834816881145776
	mov QWORD PTR [rdi+1056], rax
	movabs rax, -6792360689605496120
	mov QWORD PTR [rdi+1064], rax
	movabs rax, 1182022353919746099
	mov QWORD PTR [rdi+1072], rax
	movabs rax, -1568076740144583042
	mov QWORD PTR [rdi+1080], rax
	movabs rax, 5288807035842873173
	mov QWORD PTR [rdi+1088], rax
	movabs rax, 9153242649671505601
	mov QWORD PTR [rdi+1096], rax
	movabs rax, -1005727007372520193
	mov QWORD PTR [rdi+1104], rax
	movabs rax, -8881387266167972628
	mov QWORD PTR [rdi+1112], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1024]
	mov rdx, QWORD PTR [rdi+736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1032]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1040]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1048]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+1056]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+1064]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+1072]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+1080]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+1088]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+1096]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+1104]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+1112]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+1120]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+1128]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+1136]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1144]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1152]
	mov rdx, QWORD PTR [rdi+864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1160]
	mov rdx, QWORD PTR [rdi+872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	movabs rax, 7378753721756658010
	mov QWORD PTR [rdi+880], rax
	movabs rax, 6528712692459021658
	mov QWORD PTR [rdi+888], rax
	movabs rax, 7307483648361866581
	mov QWORD PTR [rdi+896], rax
	movabs rax, 6148914691236517205
	mov QWORD PTR [rdi+904], rax
	mov QWORD PTR [rdi+912], rax
	mov QWORD PTR [rdi+920], rax
	xor eax, eax
	mov QWORD PTR [rdi+928], rax
	mov r8, QWORD PTR [rdi+880]
	add r8, QWORD PTR [rdi+1552]
	mov QWORD PTR [rdi+880], r8
	mov r8, QWORD PTR [rdi+888]
	adc r8, QWORD PTR [rdi+1560]
	mov QWORD PTR [rdi+888], r8
	mov r8, QWORD PTR [rdi+896]
	adc r8, QWORD PTR [rdi+1568]
	mov QWORD PTR [rdi+896], r8
	mov r8, QWORD PTR [rdi+904]
	adc r8, QWORD PTR [rdi+1576]
	mov QWORD PTR [rdi+904], r8
	mov r8, QWORD PTR [rdi+912]
	adc r8, QWORD PTR [rdi+1584]
	mov QWORD PTR [rdi+912], r8
	mov r8, QWORD PTR [rdi+920]
	adc r8, QWORD PTR [rdi+1592]
	mov QWORD PTR [rdi+920], r8
	mov r8, QWORD PTR [rdi+928]
	adc r8, 0
	mov QWORD PTR [rdi+928], r8
	mov rax, QWORD PTR [rdi+880]
	or rax, QWORD PTR [rdi+888]
	or rax, QWORD PTR [rdi+896]
	or rax, QWORD PTR [rdi+904]
	or rax, QWORD PTR [rdi+912]
	or rax, QWORD PTR [rdi+920]
	xor ecx, ecx
	sub rcx, rax
	sbb rcx, rcx
	movabs rax, -4712017146467790417
	mov QWORD PTR [rdi+1024], rax
	movabs rax, 6597926542241086814
	mov QWORD PTR [rdi+1032], rax
	movabs rax, -1935563085145382929
	mov QWORD PTR [rdi+1040], rax
	movabs rax, 6447733277936512960
	mov QWORD PTR [rdi+1048], rax
	movabs rax, -5443834816881145776
	mov QWORD PTR [rdi+1056], rax
	movabs rax, -6792360689605496120
	mov QWORD PTR [rdi+1064], rax
	movabs rax, -1182022349624778804
	mov QWORD PTR [rdi+1072], rax
	movabs rax, 1568076735849615745
	mov QWORD PTR [rdi+1080], rax
	movabs rax, -5288807035842873175
	mov QWORD PTR [rdi+1088], rax
	movabs rax, -9153242649671505602
	mov QWORD PTR [rdi+1096], rax
	movabs rax, 1005727007372520192
	mov QWORD PTR [rdi+1104], rax
	movabs rax, 8881387266167972627
	mov QWORD PTR [rdi+1112], rax
	movabs rax, -4294967295
	mov QWORD PTR [rdi+1120], rax
	mov eax, -1
	mov QWORD PTR [rdi+1128], rax
	mov eax, 1
	mov QWORD PTR [rdi+1136], rax
	xor eax, eax
	mov QWORD PTR [rdi+1144], rax
	mov QWORD PTR [rdi+1152], rax
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1024]
	mov rdx, QWORD PTR [rdi+736]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+736], rax
	mov rax, QWORD PTR [rdi+1032]
	mov rdx, QWORD PTR [rdi+744]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+744], rax
	mov rax, QWORD PTR [rdi+1040]
	mov rdx, QWORD PTR [rdi+752]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+752], rax
	mov rax, QWORD PTR [rdi+1048]
	mov rdx, QWORD PTR [rdi+760]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+760], rax
	mov rax, QWORD PTR [rdi+1056]
	mov rdx, QWORD PTR [rdi+768]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+768], rax
	mov rax, QWORD PTR [rdi+1064]
	mov rdx, QWORD PTR [rdi+776]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+776], rax
	mov rax, QWORD PTR [rdi+1072]
	mov rdx, QWORD PTR [rdi+784]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+784], rax
	mov rax, QWORD PTR [rdi+1080]
	mov rdx, QWORD PTR [rdi+792]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [rdi+1088]
	mov rdx, QWORD PTR [rdi+800]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+800], rax
	mov rax, QWORD PTR [rdi+1096]
	mov rdx, QWORD PTR [rdi+808]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+808], rax
	mov rax, QWORD PTR [rdi+1104]
	mov rdx, QWORD PTR [rdi+816]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+816], rax
	mov rax, QWORD PTR [rdi+1112]
	mov rdx, QWORD PTR [rdi+824]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+824], rax
	mov rax, QWORD PTR [rdi+1120]
	mov rdx, QWORD PTR [rdi+832]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+832], rax
	mov rax, QWORD PTR [rdi+1128]
	mov rdx, QWORD PTR [rdi+840]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+840], rax
	mov rax, QWORD PTR [rdi+1136]
	mov rdx, QWORD PTR [rdi+848]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+848], rax
	mov rax, QWORD PTR [rdi+1144]
	mov rdx, QWORD PTR [rdi+856]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+856], rax
	mov rax, QWORD PTR [rdi+1152]
	mov rdx, QWORD PTR [rdi+864]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+864], rax
	mov rax, QWORD PTR [rdi+1160]
	mov rdx, QWORD PTR [rdi+872]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+872], rax
	mov rbx, QWORD PTR [rdi+1456]
	mov rbp, QWORD PTR [rdi+1464]
	mov r12, QWORD PTR [rdi+1472]
	mov r13, QWORD PTR [rdi+1480]
	mov r14, QWORD PTR [rdi+1488]
	mov r15, QWORD PTR [rdi+1496]
	ret
	.p2align 6
