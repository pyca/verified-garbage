// The functions of `src/internal/vg_p521_mul_base_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_ifma:
	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	movq rsi, xmm10
	movabs rax, -6753107574710350341
	mov QWORD PTR [rdi+3024], rax
	movabs rax, -2151283406721131480
	mov QWORD PTR [rdi+3032], rax
	movabs rax, 4619003661374926103
	mov QWORD PTR [rdi+3040], rax
	movabs rax, -2937265881934711606
	mov QWORD PTR [rdi+3048], rax
	mov eax, 2
	mov QWORD PTR [rdi+3056], rax
	xor eax, eax
	mov QWORD PTR [rdi+3064], rax
	mov QWORD PTR [rdi+3072], rax
	mov QWORD PTR [rdi+3080], rax
	mov eax, 32512
	mov QWORD PTR [rdi+3088], rax
	xor eax, eax
	mov QWORD PTR [rdi+3096], rax
	mov r8, QWORD PTR [rdi+3024]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+3024], r8
	mov r8, QWORD PTR [rdi+3032]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+3032], r8
	mov r8, QWORD PTR [rdi+3040]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+3040], r8
	mov r8, QWORD PTR [rdi+3048]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+3048], r8
	mov r8, QWORD PTR [rdi+3056]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+3056], r8
	mov r8, QWORD PTR [rdi+3064]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+3064], r8
	mov r8, QWORD PTR [rdi+3072]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+3072], r8
	mov r8, QWORD PTR [rdi+3080]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+3080], r8
	mov r8, QWORD PTR [rdi+3088]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+3096]
	adc r8, 0
	mov QWORD PTR [rdi+3096], r8
	mov eax, 1
	mov QWORD PTR [rdi+3104], rax
	xor eax, eax
	mov QWORD PTR [rdi+3112], rax
	mov QWORD PTR [rdi+3120], rax
	mov QWORD PTR [rdi+3128], rax
	mov QWORD PTR [rdi+3136], rax
	mov QWORD PTR [rdi+3144], rax
	mov QWORD PTR [rdi+3152], rax
	mov QWORD PTR [rdi+3160], rax
	mov QWORD PTR [rdi+3168], rax
	mov QWORD PTR [rdi+3176], rax
	mov QWORD PTR [rdi+3184], rax
	movabs rax, 4611686018427355136
	mov QWORD PTR [rdi+2560], rax
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	mov QWORD PTR [rdi+2584], rax
	movabs rax, 4611686018427371520
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+2624], rax
	mov QWORD PTR [rdi+2632], rax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+2656], rax
	mov QWORD PTR [rdi+2664], rax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	xor eax, eax
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov rax, -1
	mov QWORD PTR [rdi+2704], rax
	xor eax, eax
	mov QWORD PTR [rdi+2712], rax
	mov QWORD PTR [rdi+2720], rax
	mov QWORD PTR [rdi+2728], rax
	mov rax, -1
	mov QWORD PTR [rdi+2736], rax
	mov QWORD PTR [rdi+2744], rax
	xor eax, eax
	mov QWORD PTR [rdi+2752], rax
	mov QWORD PTR [rdi+2760], rax
	mov QWORD PTR [rdi+2768], rax
	mov QWORD PTR [rdi+2776], rax
	mov QWORD PTR [rdi+2784], rax
	mov QWORD PTR [rdi+2792], rax
	mov QWORD PTR [rdi+2800], rax
	mov QWORD PTR [rdi+2808], rax
	mov QWORD PTR [rdi+2816], rax
	mov QWORD PTR [rdi+2824], rax
	mov r10, rdi
	add r10, 2560
	xor ebx, ebx
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3328], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3336], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3344], rax
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3360], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3368], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3376], rax
	xor eax, eax
	mov QWORD PTR [rdi+3384], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3392], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3400], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3408], rax
	xor eax, eax
	mov QWORD PTR [rdi+3416], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3424], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3432], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3440], rax
	xor eax, eax
	mov QWORD PTR [rdi+3448], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3456], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3464], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3472], rax
	xor eax, eax
	mov QWORD PTR [rdi+3480], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3488], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3496], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3504], rax
	xor eax, eax
	mov QWORD PTR [rdi+3512], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3520], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3528], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3536], rax
	xor eax, eax
	mov QWORD PTR [rdi+3544], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3552], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3560], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3568], rax
	xor eax, eax
	mov QWORD PTR [rdi+3576], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+3584], rax
	movabs rax, 2251799813685240
	mov QWORD PTR [rdi+3592], rax
	movabs rax, 18014398509481920
	mov QWORD PTR [rdi+3600], rax
	xor eax, eax
	mov QWORD PTR [rdi+3608], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3616], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3624], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3632], rax
	xor eax, eax
	mov QWORD PTR [rdi+3640], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+3648], rax
	movabs rax, 1125899906842616
	mov QWORD PTR [rdi+3656], rax
	movabs rax, 9007199254740928
	mov QWORD PTR [rdi+3664], rax
	xor eax, eax
	mov QWORD PTR [rdi+3672], rax
	movabs rax, 3377699720527867
	mov QWORD PTR [rdi+24096], rax
	mov QWORD PTR [rdi+24104], rax
	mov QWORD PTR [rdi+24112], rax
	mov QWORD PTR [rdi+24120], rax
	movabs rax, 2533274790395903
	mov QWORD PTR [rdi+24128], rax
	mov QWORD PTR [rdi+24136], rax
	mov QWORD PTR [rdi+24144], rax
	mov QWORD PTR [rdi+24152], rax
	movabs rax, 1407374883553275
	mov QWORD PTR [rdi+24160], rax
	mov QWORD PTR [rdi+24168], rax
	mov QWORD PTR [rdi+24176], rax
	mov QWORD PTR [rdi+24184], rax
	movabs rax, 844424930131962
	mov QWORD PTR [rdi+24192], rax
	mov QWORD PTR [rdi+24200], rax
	mov QWORD PTR [rdi+24208], rax
	mov QWORD PTR [rdi+24216], rax
	movabs rax, 703687441776639
	mov QWORD PTR [rdi+24224], rax
	mov QWORD PTR [rdi+24232], rax
	mov QWORD PTR [rdi+24240], rax
	mov QWORD PTR [rdi+24248], rax
	movabs rax, 140737488355327
	mov QWORD PTR [rdi+24256], rax
	mov QWORD PTR [rdi+24264], rax
	mov QWORD PTR [rdi+24272], rax
	mov QWORD PTR [rdi+24280], rax
	movabs rax, 844424930131956
	mov QWORD PTR [rdi+24288], rax
	mov QWORD PTR [rdi+24296], rax
	mov QWORD PTR [rdi+24304], rax
	mov QWORD PTR [rdi+24312], rax
	movabs rax, 140737488355319
	mov QWORD PTR [rdi+24320], rax
	mov QWORD PTR [rdi+24328], rax
	mov QWORD PTR [rdi+24336], rax
	mov QWORD PTR [rdi+24344], rax
	movabs rax, 140737488355323
	mov QWORD PTR [rdi+24352], rax
	mov QWORD PTR [rdi+24360], rax
	mov QWORD PTR [rdi+24368], rax
	mov QWORD PTR [rdi+24376], rax
	movabs rax, 140737488355325
	mov QWORD PTR [rdi+24384], rax
	mov QWORD PTR [rdi+24392], rax
	mov QWORD PTR [rdi+24400], rax
	mov QWORD PTR [rdi+24408], rax
	movabs rax, 555631604026832970
	mov QWORD PTR [rdi+24416], rax
	mov QWORD PTR [rdi+24424], rax
	mov QWORD PTR [rdi+24432], rax
	mov QWORD PTR [rdi+24440], rax
	movabs rax, 833447406040248468
	mov QWORD PTR [rdi+24448], rax
	mov QWORD PTR [rdi+24456], rax
	mov QWORD PTR [rdi+24464], rax
	mov QWORD PTR [rdi+24472], rax
	movabs rax, 1111263208053663966
	mov QWORD PTR [rdi+24480], rax
	mov QWORD PTR [rdi+24488], rax
	mov QWORD PTR [rdi+24496], rax
	mov QWORD PTR [rdi+24504], rax
	movabs rax, 277815802013415498
	mov QWORD PTR [rdi+24512], rax
	mov QWORD PTR [rdi+24520], rax
	mov QWORD PTR [rdi+24528], rax
	mov QWORD PTR [rdi+24536], rax
	movabs rax, 281474976710655
	mov QWORD PTR [rdi+24544], rax
	mov QWORD PTR [rdi+24552], rax
	mov QWORD PTR [rdi+24560], rax
	mov QWORD PTR [rdi+24568], rax
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 YMMWORD PTR [rdi+8768], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 YMMWORD PTR [rdi+8800], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3360]
	vmovdqu64 YMMWORD PTR [rdi+8832], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3360]
	vmovdqu64 YMMWORD PTR [rdi+8864], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3392]
	vmovdqu64 YMMWORD PTR [rdi+8896], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3392]
	vmovdqu64 YMMWORD PTR [rdi+8928], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3424]
	vmovdqu64 YMMWORD PTR [rdi+8960], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3424]
	vmovdqu64 YMMWORD PTR [rdi+8992], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3456]
	vmovdqu64 YMMWORD PTR [rdi+9024], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3456]
	vmovdqu64 YMMWORD PTR [rdi+9056], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3488]
	vmovdqu64 YMMWORD PTR [rdi+9088], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3488]
	vmovdqu64 YMMWORD PTR [rdi+9120], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3520]
	vmovdqu64 YMMWORD PTR [rdi+9152], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3520]
	vmovdqu64 YMMWORD PTR [rdi+9184], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3552]
	vmovdqu64 YMMWORD PTR [rdi+9216], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3552]
	vmovdqu64 YMMWORD PTR [rdi+9248], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3584]
	vmovdqu64 YMMWORD PTR [rdi+9280], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3584]
	vmovdqu64 YMMWORD PTR [rdi+9312], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3616]
	vmovdqu64 YMMWORD PTR [rdi+9344], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3616]
	vmovdqu64 YMMWORD PTR [rdi+9376], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3648]
	vmovdqu64 YMMWORD PTR [rdi+9408], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3648]
	vmovdqu64 YMMWORD PTR [rdi+9440], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24096]
	vmovdqu64 YMMWORD PTR [rdi+7808], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24096]
	vmovdqu64 YMMWORD PTR [rdi+7840], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24128]
	vmovdqu64 YMMWORD PTR [rdi+7872], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24128]
	vmovdqu64 YMMWORD PTR [rdi+7904], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24160]
	vmovdqu64 YMMWORD PTR [rdi+7936], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24160]
	vmovdqu64 YMMWORD PTR [rdi+7968], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24192]
	vmovdqu64 YMMWORD PTR [rdi+8000], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24192]
	vmovdqu64 YMMWORD PTR [rdi+8032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24224]
	vmovdqu64 YMMWORD PTR [rdi+8064], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24224]
	vmovdqu64 YMMWORD PTR [rdi+8096], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24256]
	vmovdqu64 YMMWORD PTR [rdi+8128], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24256]
	vmovdqu64 YMMWORD PTR [rdi+8160], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24288]
	vmovdqu64 YMMWORD PTR [rdi+8192], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24288]
	vmovdqu64 YMMWORD PTR [rdi+8224], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24320]
	vmovdqu64 YMMWORD PTR [rdi+8256], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24320]
	vmovdqu64 YMMWORD PTR [rdi+8288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24352]
	vmovdqu64 YMMWORD PTR [rdi+8320], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24352]
	vmovdqu64 YMMWORD PTR [rdi+8352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24384]
	vmovdqu64 YMMWORD PTR [rdi+8384], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24384]
	vmovdqu64 YMMWORD PTR [rdi+8416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24416]
	vmovdqu64 YMMWORD PTR [rdi+8448], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24416]
	vmovdqu64 YMMWORD PTR [rdi+8480], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24448]
	vmovdqu64 YMMWORD PTR [rdi+8512], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24448]
	vmovdqu64 YMMWORD PTR [rdi+8544], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24480]
	vmovdqu64 YMMWORD PTR [rdi+8576], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24480]
	vmovdqu64 YMMWORD PTR [rdi+8608], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24512]
	vmovdqu64 YMMWORD PTR [rdi+8640], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24512]
	vmovdqu64 YMMWORD PTR [rdi+8672], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24544]
	vmovdqu64 YMMWORD PTR [rdi+8704], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+24544]
	vmovdqu64 YMMWORD PTR [rdi+8736], ymm0
	mov r15, rdi
	add r15, 3328
	mov r13d, 2
20:
	call {vg_p521_leaf8_ifma}
	add r15, 1408
	sub r13, 1
	jne 20b
	mov r15, rdi
	add r15, 11136
	mov r13d, 7
21:
	call {vg_p521_leaf8_ifma}
	add r15, 1408
	sub r13, 1
	jne 21b
	mov eax, 0
	kmovw k2, eax
	kmovw k3, eax
	kmovw k4, eax
	kmovw k5, eax
	kmovw k6, eax
	kmovw k7, eax
	mov r8d, 0
	mov r9d, 0
	mov edx, 0
	mov r10d, 0
	mov r11d, 0
	mov r10d, 3904
	mov eax, 17
	kmovw k2, eax
	mov eax, 34
	kmovw k3, eax
	mov eax, 68
	kmovw k4, eax
	mov eax, 136
	kmovw k5, eax
	mov r8d, 1664
	mov r9d, 2368
	mov edx, 3072
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 5568
	mov r9d, 6272
	mov edx, 10496
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 10496
	mov r9d, 3072
	mov edx, 10496
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 6976
	mov r9d, 7680
	mov edx, 10848
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 10496
	mov r9d, 10848
	mov edx, 10848
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 10848
	mov r9d, 10848
	mov edx, 11200
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 11200
	mov r9d, 10848
	mov edx, 11552
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 6976
	mov r9d, 7680
	mov edx, 11904
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 6976
	mov r9d, 7680
	mov edx, 6976
	call {vg_p521_add_ifma_zmm}
	mov r8d, 11200
	mov r9d, 6976
	mov edx, 6976
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 7328
	mov r9d, 8032
	mov edx, 7680
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 7680
	mov r9d, 10496
	mov edx, 7680
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 7680
	mov r9d, 7680
	mov edx, 10496
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 6976
	mov r9d, 10496
	mov edx, 10496
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 6976
	mov r9d, 10496
	mov edx, 6976
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 7680
	mov r9d, 6976
	mov edx, 7680
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 7328
	mov r9d, 8032
	mov edx, 7328
	call {vg_p521_add3_ifma_zmm}
	mov r8d, 7328
	mov r9d, 11552
	mov edx, 7328
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 7680
	mov r9d, 7328
	mov edx, 7680
	call {vg_p521_add_ifma_zmm}
	mov r8d, 11904
	mov r9d, 3072
	mov edx, 3072
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 5568
	mov r9d, 6272
	mov edx, 6976
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 6976
	mov r9d, 11904
	mov edx, 6976
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 5568
	mov r9d, 6272
	mov edx, 5568
	call {vg_p521_add_ifma_zmm}
	mov r8d, 11200
	mov r9d, 5568
	mov edx, 5568
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5920
	mov r9d, 6624
	mov edx, 6272
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 6272
	mov r9d, 3072
	mov edx, 6272
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 6272
	mov r9d, 6272
	mov edx, 3072
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5568
	mov r9d, 3072
	mov edx, 3072
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 5568
	mov r9d, 3072
	mov edx, 5568
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 6272
	mov r9d, 5568
	mov edx, 6272
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 5920
	mov r9d, 6624
	mov edx, 5920
	call {vg_p521_add3_ifma_zmm}
	mov r8d, 5920
	mov r9d, 11552
	mov edx, 5920
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 6272
	mov r9d, 5920
	mov edx, 6272
	call {vg_p521_add_ifma_zmm}
	mov r8d, 1664
	mov r9d, 2368
	mov edx, 1664
	call {vg_p521_add_ifma_zmm}
	mov r8d, 11200
	mov r9d, 1664
	mov edx, 11200
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2016
	mov r9d, 2720
	mov edx, 1664
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 1664
	mov r9d, 6976
	mov edx, 1664
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 1664
	mov r9d, 1664
	mov edx, 2368
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 11200
	mov r9d, 2368
	mov edx, 2368
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 11200
	mov r9d, 2368
	mov edx, 11200
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 1664
	mov r9d, 11200
	mov edx, 1664
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 2016
	mov r9d, 2720
	mov edx, 2016
	call {vg_p521_add3_ifma_zmm}
	mov r8d, 2016
	mov r9d, 11552
	mov edx, 2016
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 1664
	mov r9d, 2016
	mov edx, 1664
	call {vg_p521_add_ifma_zmm}
	mov r8d, 8384
	mov r9d, 9088
	mov edx, 2016
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 10848
	mov r9d, 2016
	mov edx, 2016
	call {vg_p521_mul_ifma_zmm}
	mov r10, rdi
	add r10, 2560
	mov r15, rdi
	add r15, 11136
	call {vg_p521_leaf8_ifma}
	mov eax, 0
	kmovw k2, eax
	kmovw k3, eax
	kmovw k4, eax
	kmovw k5, eax
	kmovw k6, eax
	kmovw k7, eax
	mov r8d, 0
	mov r9d, 0
	mov edx, 0
	mov r10d, 0
	mov r11d, 0
	mov r10d, 3904
	mov eax, 17
	kmovw k2, eax
	mov eax, 34
	kmovw k3, eax
	mov eax, 68
	kmovw k4, eax
	mov eax, 136
	kmovw k5, eax
	mov r8d, 9792
	mov r9d, 5568
	mov edx, 2720
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 2016
	mov r9d, 2720
	mov edx, 2720
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2720
	mov r9d, 2720
	mov edx, 6624
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 6624
	mov r9d, 2720
	mov edx, 6976
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 9792
	mov r9d, 5568
	mov edx, 7328
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 9792
	mov r9d, 5568
	mov edx, 8032
	call {vg_p521_add_ifma_zmm}
	mov r8d, 6624
	mov r9d, 8032
	mov edx, 8032
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 10144
	mov r9d, 5920
	mov edx, 11200
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 11200
	mov r9d, 2016
	mov edx, 11200
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 11200
	mov r9d, 11200
	mov edx, 2016
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8032
	mov r9d, 2016
	mov edx, 2016
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 8032
	mov r9d, 2016
	mov edx, 8032
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 11200
	mov r9d, 8032
	mov edx, 11200
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 10144
	mov r9d, 5920
	mov edx, 10144
	call {vg_p521_add3_ifma_zmm}
	mov r8d, 10144
	mov r9d, 6976
	mov edx, 10144
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 11200
	mov r9d, 10144
	mov edx, 11200
	call {vg_p521_add_ifma_zmm}
	mov r8d, 10848
	mov r9d, 7328
	mov edx, 10848
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8384
	mov r9d, 9088
	mov edx, 5920
	call {vg_p521_add_ifma_zmm}
	mov r8d, 6624
	mov r9d, 5920
	mov edx, 5920
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8736
	mov r9d, 9440
	mov edx, 7328
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 7328
	mov r9d, 10848
	mov edx, 7328
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 7328
	mov r9d, 7328
	mov edx, 8032
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5920
	mov r9d, 8032
	mov edx, 8032
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 5920
	mov r9d, 8032
	mov edx, 5920
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 7328
	mov r9d, 5920
	mov edx, 7328
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 8736
	mov r9d, 9440
	mov edx, 8736
	call {vg_p521_add3_ifma_zmm}
	mov r8d, 8736
	mov r9d, 6976
	mov edx, 8736
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 7328
	mov r9d, 8736
	mov edx, 7328
	call {vg_p521_add_ifma_zmm}
	mov r10, rdi
	add r10, 2560
	mov r15, rdi
	add r15, 23104
	call {vg_p521_leaf8_ifma}
	mov eax, 0
	kmovw k2, eax
	kmovw k3, eax
	kmovw k4, eax
	kmovw k5, eax
	kmovw k6, eax
	kmovw k7, eax
	mov r8d, 0
	mov r9d, 0
	mov edx, 0
	mov r10d, 0
	mov r11d, 0
	mov r10d, 3904
	mov eax, 17
	kmovw k2, eax
	mov eax, 34
	kmovw k3, eax
	mov eax, 68
	kmovw k4, eax
	mov eax, 136
	kmovw k5, eax
	mov r8d, 11552
	mov r9d, 6624
	mov edx, 11552
	call {vg_p521_mul_ifma_zmm}
	mov r11d, 0
	mov ecx, 11
22:
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+23808]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+8768]
	vpxorq zmm18, zmm18, zmm18
	vpermq zmm30, zmm17, 0
	vmovdqa64 zmm31, zmm30
	vpaddq zmm30, zmm30, zmm30
	vpaddq zmm30, zmm30, zmm31
	vpaddq zmm18, zmm18, zmm30
	vpsllq zmm30, zmm16, 1
	vpsubq zmm18, zmm18, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+r11*2+23808], zmm18
	lea r11, QWORD PTR [r11+32]
	sub rcx, 1
	jne 22b
	mov r8d, 11904
	mov r9d, 6976
	mov edx, 11904
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 8384
	mov r9d, 9088
	mov edx, 8384
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 9792
	mov r9d, 5568
	mov edx, 9792
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 8384
	mov r9d, 9792
	mov edx, 8384
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 8384
	mov r9d, 8384
	mov edx, 5568
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5568
	mov r9d, 8384
	mov edx, 5920
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5568
	mov r9d, 2368
	mov edx, 5568
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5920
	mov r9d, 1664
	mov edx, 5920
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8384
	mov r9d, 8384
	mov edx, 1664
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 1664
	mov r9d, 8384
	mov edx, 2368
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 1664
	mov r9d, 3072
	mov edx, 1664
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2368
	mov r9d, 6272
	mov edx, 2368
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8384
	mov r9d, 8384
	mov edx, 3072
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 3072
	mov r9d, 8384
	mov edx, 8384
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 3072
	mov r9d, 10496
	mov edx, 3072
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8384
	mov r9d, 7680
	mov edx, 8384
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5568
	mov r9d, 1664
	mov edx, 6272
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 3072
	mov r9d, 8032
	mov edx, 6624
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 6624
	mov r9d, 6272
	mov edx, 6624
	call {vg_p521_mul_ca_ifma_zmm}
	mov r11d, 0
	mov ecx, 11
23:
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+4032]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+23104]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+r11*2+8768]
	vmovdqa64 zmm19, zmm17
	vpermq zmm30, zmm18, 0
	vpsllq zmm30, zmm30, 2
	vpaddq zmm19, zmm19, zmm30
	vpsubq zmm19, zmm19, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+r11*2+13952], zmm19
	lea r11, QWORD PTR [r11+32]
	sub rcx, 1
	jne 23b
	mov r8d, 6976
	mov r9d, 6624
	mov edx, 6976
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 6976
	mov r9d, 6976
	mov edx, 7680
	call {vg_p521_add_ifma_zmm}
	mov r8d, 7680
	mov r9d, 7680
	mov edx, 7680
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 7680
	mov r9d, 6976
	mov edx, 8736
	call {vg_p521_mul_ifma_zmm}
	mov r11d, 0
	mov ecx, 11
24:
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+4032]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+23104]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+r11*2+8768]
	vmovdqa64 zmm19, zmm17
	vpermq zmm30, zmm18, 0
	vpsllq zmm30, zmm30, 2
	vpaddq zmm19, zmm19, zmm30
	vpsubq zmm19, zmm19, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+r11*2+18176], zmm19
	lea r11, QWORD PTR [r11+32]
	sub rcx, 1
	jne 24b
	mov r8d, 2016
	mov r9d, 11552
	mov edx, 2016
	call {vg_p521_add_ifma_zmm}
	mov r8d, 2016
	mov r9d, 7680
	mov edx, 2016
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 11200
	mov r9d, 11904
	mov edx, 9440
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 9440
	mov r9d, 6624
	mov edx, 9440
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 9440
	mov r9d, 9440
	mov edx, 6624
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2016
	mov r9d, 6624
	mov edx, 6624
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 2016
	mov r9d, 6624
	mov edx, 2016
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 9440
	mov r9d, 2016
	mov edx, 9440
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 11200
	mov r9d, 11904
	mov edx, 11200
	call {vg_p521_add_ifma_zmm}
	mov r8d, 8736
	mov r9d, 11200
	mov edx, 11200
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 9440
	mov r9d, 11200
	mov edx, 9440
	call {vg_p521_add_ifma_zmm}
	mov r8d, 9088
	mov r9d, 6272
	mov edx, 6272
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 3072
	mov r9d, 8032
	mov edx, 2016
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 2016
	mov r9d, 9088
	mov edx, 2016
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 8032
	mov r9d, 3072
	mov edx, 8032
	call {vg_p521_add_ifma_zmm}
	mov r8d, 8032
	mov r9d, 7680
	mov edx, 8032
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 8384
	mov r9d, 7328
	mov edx, 3072
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 3072
	mov r9d, 6272
	mov edx, 3072
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 3072
	mov r9d, 3072
	mov edx, 6272
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 8032
	mov r9d, 6272
	mov edx, 6272
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 8032
	mov r9d, 6272
	mov edx, 8032
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 3072
	mov r9d, 8032
	mov edx, 3072
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 7328
	mov r9d, 8384
	mov edx, 7328
	call {vg_p521_add_ifma_zmm}
	mov r8d, 8736
	mov r9d, 7328
	mov edx, 7328
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 3072
	mov r9d, 7328
	mov edx, 3072
	call {vg_p521_add_ifma_zmm}
	mov r8d, 5568
	mov r9d, 1664
	mov edx, 5568
	call {vg_p521_add_ifma_zmm}
	mov r8d, 7680
	mov r9d, 5568
	mov edx, 7680
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 5920
	mov r9d, 2368
	mov edx, 1664
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 2016
	mov r9d, 1664
	mov edx, 2016
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2016
	mov r9d, 2016
	mov edx, 1664
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 7680
	mov r9d, 1664
	mov edx, 1664
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 7680
	mov r9d, 1664
	mov edx, 7680
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 2016
	mov r9d, 7680
	mov edx, 2016
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 5920
	mov r9d, 2368
	mov edx, 5920
	call {vg_p521_add_ifma_zmm}
	mov r8d, 8736
	mov r9d, 5920
	mov edx, 8736
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2016
	mov r9d, 8736
	mov edx, 2016
	call {vg_p521_add_ifma_zmm}
	mov r8d, 1664
	mov r9d, 6272
	mov edx, 2368
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 2368
	mov r9d, 2368
	mov edx, 5568
	call {vg_p521_add_ifma_zmm}
	mov r8d, 5568
	mov r9d, 5568
	mov edx, 5568
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 5568
	mov r9d, 2368
	mov edx, 5920
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 6272
	mov r9d, 1664
	mov edx, 6272
	call {vg_p521_add_ifma_zmm}
	mov r8d, 6272
	mov r9d, 5568
	mov edx, 6272
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 2016
	mov r9d, 3072
	mov edx, 1664
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 1664
	mov r9d, 1664
	mov edx, 7328
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 6272
	mov r9d, 7328
	mov edx, 7328
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 6272
	mov r9d, 7328
	mov edx, 6272
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 1664
	mov r9d, 6272
	mov edx, 1664
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 3072
	mov r9d, 2016
	mov edx, 3072
	call {vg_p521_add_ifma_zmm}
	mov r8d, 3072
	mov r9d, 5920
	mov edx, 3072
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 1664
	mov r9d, 3072
	mov edx, 1664
	call {vg_p521_add_ifma_zmm}
	mov r8d, 5568
	mov r9d, 6624
	mov edx, 5568
	call {vg_p521_mul_ifma_zmm}
	mov r11d, 0
	mov ecx, 11
25:
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+18880]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+8768]
	vpxorq zmm18, zmm18, zmm18
	vpermq zmm30, zmm17, 0
	vmovdqa64 zmm31, zmm30
	vpaddq zmm30, zmm30, zmm30
	vpaddq zmm30, zmm30, zmm30
	vpaddq zmm30, zmm30, zmm31
	vpaddq zmm18, zmm18, zmm30
	vpsllq zmm30, zmm16, 1
	vpsubq zmm18, zmm18, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+r11*2+18880], zmm18
	lea r11, QWORD PTR [r11+32]
	sub rcx, 1
	jne 25b
	mov r8d, 9440
	mov r9d, 5920
	mov edx, 9440
	call {vg_p521_mul_ca_ifma_zmm}
	mov r11d, 0
	mov ecx, 11
26:
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+r11*2+14656]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+r11*2+11136]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+r11*2+8768]
	vmovdqa64 zmm19, zmm17
	vpermq zmm30, zmm18, 0
	vpsllq zmm30, zmm30, 2
	vpaddq zmm19, zmm19, zmm30
	vpsubq zmm19, zmm19, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+r11*2+4032], zmm19
	lea r11, QWORD PTR [r11+32]
	sub rcx, 1
	jne 26b
	mov r8d, 2016
	mov r9d, 2016
	mov edx, 3072
	call {vg_p521_add_ifma_zmm}
	mov r8d, 3072
	mov r9d, 3072
	mov edx, 3072
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 3072
	mov r9d, 2016
	mov edx, 5920
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 7328
	mov r9d, 5568
	mov edx, 7328
	call {vg_p521_add_ifma_zmm}
	mov r8d, 7328
	mov r9d, 3072
	mov edx, 7328
	call {vg_p521_mul_ca_ifma_zmm}
	mov r8d, 1664
	mov r9d, 9440
	mov edx, 3072
	call {vg_p521_sub3_ifma_zmm}
	mov r8d, 3072
	mov r9d, 3072
	mov edx, 5568
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 7328
	mov r9d, 5568
	mov edx, 5568
	call {vg_p521_sub2_ifma_zmm}
	mov r8d, 7328
	mov r9d, 5568
	mov edx, 7328
	call {vg_p521_dsub_ifma_zmm}
	mov r8d, 3072
	mov r9d, 7328
	mov edx, 3072
	call {vg_p521_mul_ca_cb_ifma_zmm}
	mov r8d, 1664
	mov r9d, 9440
	mov edx, 1664
	call {vg_p521_add_ifma_zmm}
	mov r8d, 5920
	mov r9d, 1664
	mov edx, 5920
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 3072
	mov r9d, 5920
	mov edx, 3072
	call {vg_p521_add_ifma_zmm}
	mov r8d, 6976
	mov r9d, 6976
	mov edx, 6976
	call {vg_p521_add_ifma_zmm}
	mov r8d, 2720
	mov r9d, 6976
	mov edx, 2720
	call {vg_p521_mul_ifma_zmm}
	mov r8d, 2368
	mov r9d, 2368
	mov edx, 2368
	call {vg_p521_add_ifma_zmm}
	mov r8d, 2720
	mov r9d, 2368
	mov edx, 2720
	call {vg_p521_mul_cb_ifma_zmm}
	mov r8d, 2016
	mov r9d, 2016
	mov edx, 2016
	call {vg_p521_add_ifma_zmm}
	mov r8d, 2720
	mov r9d, 2016
	mov edx, 2720
	call {vg_p521_mul_cb_ifma_zmm}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8768]
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8832]
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8896]
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8960]
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9024]
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9088]
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9152]
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9216]
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9280]
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9344]
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+9408]
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7808]
	vmovdqu64 YMMWORD PTR [rdi+24096], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7872]
	vmovdqu64 YMMWORD PTR [rdi+24128], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+7936]
	vmovdqu64 YMMWORD PTR [rdi+24160], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8000]
	vmovdqu64 YMMWORD PTR [rdi+24192], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8064]
	vmovdqu64 YMMWORD PTR [rdi+24224], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8128]
	vmovdqu64 YMMWORD PTR [rdi+24256], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8192]
	vmovdqu64 YMMWORD PTR [rdi+24288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8256]
	vmovdqu64 YMMWORD PTR [rdi+24320], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8320]
	vmovdqu64 YMMWORD PTR [rdi+24352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8384]
	vmovdqu64 YMMWORD PTR [rdi+24384], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8448]
	vmovdqu64 YMMWORD PTR [rdi+24416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8512]
	vmovdqu64 YMMWORD PTR [rdi+24448], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8576]
	vmovdqu64 YMMWORD PTR [rdi+24480], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8640]
	vmovdqu64 YMMWORD PTR [rdi+24512], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+8704]
	vmovdqu64 YMMWORD PTR [rdi+24544], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11136]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11200]
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11264]
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11328]
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11392]
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11456]
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11520]
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11584]
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11648]
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11712]
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11776]
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6144]
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6208]
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6272]
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6336]
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6400]
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6464]
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6528]
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6592]
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6656]
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6720]
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6784]
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5440]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5504]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5568]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5632]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5696]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5760]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5824]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5888]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5952]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6016]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6080]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11168]
	vmovdqu64 YMMWORD PTR [rdi+6848], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11232]
	vmovdqu64 YMMWORD PTR [rdi+6880], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11296]
	vmovdqu64 YMMWORD PTR [rdi+6912], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11360]
	vmovdqu64 YMMWORD PTR [rdi+6944], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11424]
	vmovdqu64 YMMWORD PTR [rdi+6976], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11488]
	vmovdqu64 YMMWORD PTR [rdi+7008], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11552]
	vmovdqu64 YMMWORD PTR [rdi+7040], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11616]
	vmovdqu64 YMMWORD PTR [rdi+7072], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11680]
	vmovdqu64 YMMWORD PTR [rdi+7104], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11744]
	vmovdqu64 YMMWORD PTR [rdi+7136], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+11808]
	vmovdqu64 YMMWORD PTR [rdi+7168], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6176]
	vmovdqu64 YMMWORD PTR [rdi+7200], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6240]
	vmovdqu64 YMMWORD PTR [rdi+7232], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6304]
	vmovdqu64 YMMWORD PTR [rdi+7264], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6368]
	vmovdqu64 YMMWORD PTR [rdi+7296], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6432]
	vmovdqu64 YMMWORD PTR [rdi+7328], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6496]
	vmovdqu64 YMMWORD PTR [rdi+7360], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6560]
	vmovdqu64 YMMWORD PTR [rdi+7392], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6624]
	vmovdqu64 YMMWORD PTR [rdi+7424], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6688]
	vmovdqu64 YMMWORD PTR [rdi+7456], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6752]
	vmovdqu64 YMMWORD PTR [rdi+7488], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6816]
	vmovdqu64 YMMWORD PTR [rdi+7520], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5472]
	vmovdqu64 YMMWORD PTR [rdi+8192], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5536]
	vmovdqu64 YMMWORD PTR [rdi+8224], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5600]
	vmovdqu64 YMMWORD PTR [rdi+8256], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5664]
	vmovdqu64 YMMWORD PTR [rdi+8288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5728]
	vmovdqu64 YMMWORD PTR [rdi+8320], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5792]
	vmovdqu64 YMMWORD PTR [rdi+8352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5856]
	vmovdqu64 YMMWORD PTR [rdi+8384], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5920]
	vmovdqu64 YMMWORD PTR [rdi+8416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+5984]
	vmovdqu64 YMMWORD PTR [rdi+8448], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6048]
	vmovdqu64 YMMWORD PTR [rdi+8480], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rdi+6112]
	vmovdqu64 YMMWORD PTR [rdi+8512], ymm0
	mov r10, rdi
	add r10, 24096
	mov eax, 1
	kmovw k2, eax
	mov eax, 2
	kmovw k3, eax
	mov eax, 4
	kmovw k4, eax
	mov eax, 8
	kmovw k5, eax
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6848]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm16, 232
	vpaddq ymm18 {k6}, ymm18, ymm30
	vpermq ymm30, ymm17, 132
	vpaddq ymm18 {k7}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm16, 237
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpermq ymm30, ymm17, 212
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+3680], ymm18
	vmovdqu64 YMMWORD PTR [r11+6848], ymm19
	add r11, 32
	sub rcx, 1
	jne 27b
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7200]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm16, 232
	vpaddq ymm18 {k6}, ymm18, ymm30
	vpermq ymm30, ymm17, 132
	vpaddq ymm18 {k7}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm16, 237
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpermq ymm30, ymm17, 212
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+4032], ymm18
	vmovdqu64 YMMWORD PTR [r11+7200], ymm19
	add r11, 32
	sub rcx, 1
	jne 28b
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4384]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8192]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm16, 232
	vpaddq ymm18 {k6}, ymm18, ymm30
	vpermq ymm30, ymm17, 132
	vpaddq ymm18 {k7}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm16, 237
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpermq ymm30, ymm17, 212
	vpaddq ymm19 {k7}, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+4384], ymm18
	vmovdqu64 YMMWORD PTR [r11+8192], ymm19
	add r11, 32
	sub rcx, 1
	jne 29b
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+8544], ymm17
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6848]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+7200], ymm19
	add r11, 32
	sub rcx, 1
	jne 211b
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6848]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+8544], ymm19
	add r11, 32
	sub rcx, 1
	jne 212b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+8896], ymm17
	add r11, 32
	sub rcx, 1
	jne 213b
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9248]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+9248], ymm19
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+8544], ymm17
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7200]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+6848], ymm19
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7200]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+8544], ymm19
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+8896], ymm17
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9248]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+9248], ymm19
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+8896], ymm17
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+7200], ymm17
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+8896], ymm17
	add r11, 32
	sub rcx, 1
	jne 222b
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_sub2_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+7200], ymm17
	add r11, 32
	sub rcx, 1
	jne 223b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+8896], ymm17
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+7200], ymm17
	add r11, 32
	sub rcx, 1
	jne 225b
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_add_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vpermq ymm17, ymm16, 136
	vmovdqu64 YMMWORD PTR [r11+4384], ymm17
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
	vpermq ymm17, ymm16, 136
	vmovdqu64 YMMWORD PTR [r11+6848], ymm17
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
228:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vpermq ymm17, ymm16, 221
	vmovdqu64 YMMWORD PTR [r11+4032], ymm17
	add r11, 32
	sub rcx, 1
	jne 228b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
229:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
	vpermq ymm17, ymm16, 221
	vmovdqu64 YMMWORD PTR [r11+7200], ymm17
	add r11, 32
	sub rcx, 1
	jne 229b
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_sub3_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
230:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+8896], ymm17
	add r11, 32
	sub rcx, 1
	jne 230b
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
231:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+4384], ymm17
	add r11, 32
	sub rcx, 1
	jne 231b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
232:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+6848], ymm17
	add r11, 32
	sub rcx, 1
	jne 232b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+7200]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
233:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+3680], ymm17
	add r11, 32
	sub rcx, 1
	jne 233b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
234:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4384]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+9248], ymm19
	add r11, 32
	sub rcx, 1
	jne 234b
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4384]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm16
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+3680], ymm19
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
236:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7200]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+7200], ymm17
	add r11, 32
	sub rcx, 1
	jne 236b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
237:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+8192], ymm19
	add r11, 32
	sub rcx, 1
	jne 237b
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6848]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6848]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
238:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9248]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+4032], ymm19
	add r11, 32
	sub rcx, 1
	jne 238b
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+7200]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
239:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6848]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+3680], ymm19
	add r11, 32
	sub rcx, 1
	jne 239b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+6848]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+7200]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
240:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm17, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm18, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm16, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k4}, ymm19, ymm30
	vpsubq ymm19 {k3}, ymm19, QWORD PTR [r11+3680]{1to4}
	vmovdqu64 YMMWORD PTR [r11+3680], ymm19
	add r11, 32
	sub rcx, 1
	jne 240b
	lea r8, QWORD PTR [rdi+3680]
	call {vg_p521_carry_r_ifma}
	mov r10, rdi
	add r10, 2560
	call {vg_p521_words_ifma}
	mov eax, 1072
	mov ecx, 1992
	mov edx, 1072
	call {vg_p521_add_mod_p}
	mov eax, 1144
	mov ecx, 2064
	mov edx, 1144
	call {vg_p521_add_mod_p}
	mov eax, 1216
	mov ecx, 1288
	mov edx, 1216
	call {vg_p521_add_mod_p}
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
