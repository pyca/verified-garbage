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
	mov r15, rdi
	add r15, 8192
	mov r13d, 10
20:
	call {vg_p521_tree_leaf_ifma}
	add r15, 704
	sub r13, 1
	jne 20b
	add rbx, 4
	mov r13d, 10
21:
	call {vg_p521_tree_leaf_ifma}
	add r15, 704
	sub r13, 1
	jne 21b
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
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12416]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13824]
	lea r9, QWORD PTR [rdi+14528]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+15936]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+16640]
	lea r9, QWORD PTR [rdi+17344]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+18752]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+19456]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+21568]
	lea rdx, QWORD PTR [rdi+22272]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+22272]
	lea rdx, QWORD PTR [rdi+22272]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+22272]
	lea r9, QWORD PTR [rdi+22272]
	lea rdx, QWORD PTR [rdi+22624]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+22272]
	lea rdx, QWORD PTR [rdi+22976]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+21568]
	lea rdx, QWORD PTR [rdi+23328]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+21568]
	lea r9, QWORD PTR [rdi+20864]
	lea rdx, QWORD PTR [rdi+23680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+23680]
	lea rdx, QWORD PTR [rdi+23680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+21216]
	lea r9, QWORD PTR [rdi+21920]
	lea rdx, QWORD PTR [rdi+20864]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+20864]
	lea rdx, QWORD PTR [rdi+20864]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+20864]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+23680]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+21568]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+23680]
	lea r9, QWORD PTR [rdi+21568]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+21920]
	lea r9, QWORD PTR [rdi+21216]
	lea rdx, QWORD PTR [rdi+20864]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+20864]
	lea rdx, QWORD PTR [rdi+20864]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+21216]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+23328]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+19456]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+23328]
	lea rdx, QWORD PTR [rdi+23328]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+20160]
	lea r9, QWORD PTR [rdi+19456]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+19808]
	lea r9, QWORD PTR [rdi+20512]
	lea rdx, QWORD PTR [rdi+19456]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+19456]
	lea rdx, QWORD PTR [rdi+19456]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+19456]
	lea r9, QWORD PTR [rdi+19456]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+20160]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+19456]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+19456]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+20512]
	lea r9, QWORD PTR [rdi+19808]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+19456]
	lea rdx, QWORD PTR [rdi+19808]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+23328]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+18752]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+23328]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+23328]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+18752]
	lea r9, QWORD PTR [rdi+18048]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+18400]
	lea r9, QWORD PTR [rdi+19104]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+18048]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+18048]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+19104]
	lea r9, QWORD PTR [rdi+18400]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+18400]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+23328]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+16640]
	lea r9, QWORD PTR [rdi+17344]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+23328]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+17344]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+16992]
	lea r9, QWORD PTR [rdi+17696]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+16640]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+17696]
	lea r9, QWORD PTR [rdi+16992]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+16992]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+15936]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+15936]
	lea r9, QWORD PTR [rdi+15232]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+15584]
	lea r9, QWORD PTR [rdi+16288]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+15232]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+15232]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+16288]
	lea r9, QWORD PTR [rdi+15584]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13824]
	lea r9, QWORD PTR [rdi+14528]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14528]
	lea r9, QWORD PTR [rdi+13824]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14176]
	lea r9, QWORD PTR [rdi+14880]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+13824]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+13824]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+14880]
	lea r9, QWORD PTR [rdi+14176]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12416]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13120]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12768]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+12416]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+13472]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+11008]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11360]
	lea r9, QWORD PTR [rdi+12064]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+11008]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+11008]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+12064]
	lea r9, QWORD PTR [rdi+11360]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+11360]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+10656]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22624]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add3_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	mov r10, rdi
	add r10, 2560
	mov ebx, 40
	mov r15, rdi
	add r15, 8544
	call {vg_p521_tree_leaf_ifma}
	mov ebx, 84
	mov r15, rdi
	add r15, 9952
	call {vg_p521_tree_leaf_ifma}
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
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+22624]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8896]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3328]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm17, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+3680], ymm18
	add r11, 32
	sub rcx, 1
	jne 22b
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+22624]
	lea rdx, QWORD PTR [rdi+22624]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10304]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3328]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm17, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+6240], ymm18
	add r11, 32
	sub rcx, 1
	jne 23b
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+22976]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+7296], ymm19
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
25:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21568]
	vmovdqu64 ymm17, YMMWORD PTR [r11+22624]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+9952], ymm19
	add r11, 32
	sub rcx, 1
	jne 25b
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+9952]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+10304]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+10304]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+10656]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
26:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21568]
	vmovdqu64 ymm17, YMMWORD PTR [r11+22624]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vpaddq ymm20, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+11712], ymm19
	vmovdqu64 YMMWORD PTR [r11+12064], ymm20
	add r11, 32
	sub rcx, 1
	jne 26b
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+12064]
	lea rdx, QWORD PTR [rdi+12064]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+21216]
	lea r9, QWORD PTR [rdi+22976]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+12768]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12064]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+13120]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+12064]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+12768]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+21216]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+12064]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+20160]
	lea r9, QWORD PTR [rdi+18048]
	lea rdx, QWORD PTR [rdi+11712]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+11712]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+18400]
	lea r9, QWORD PTR [rdi+19808]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+13472]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+19808]
	lea r9, QWORD PTR [rdi+18400]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+11712]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+16640]
	lea r9, QWORD PTR [rdi+15232]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+16992]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+12768]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+12768]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+14176]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+14176]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+12768]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+16992]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+7296], ymm19
	add r11, 32
	sub rcx, 1
	jne 27b
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+13824]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+12416]
	lea r9, QWORD PTR [rdi+11008]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+11360]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+11360]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+14176]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14176]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+13472]
	lea r9, QWORD PTR [rdi+14176]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+8896]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+10304]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+9248]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3328]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm17, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+4384], ymm18
	add r11, 32
	sub rcx, 1
	jne 28b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12064]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3328]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm17, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18, ymm18, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+3680], ymm18
	add r11, 32
	sub rcx, 1
	jne 29b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8544]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9248]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqu64 ymm19, YMMWORD PTR [r11+10304]
	vmovdqu64 ymm20, YMMWORD PTR [r11+6240]
	vmovdqa64 ymm21, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm21, ymm21, ymm30
	vpsubq ymm21, ymm21, ymm16
	vmovdqa64 ymm22, ymm20
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm19
	vmovdqu64 YMMWORD PTR [r11+3680], ymm21
	vmovdqu64 YMMWORD PTR [r11+5536], ymm22
	add r11, 32
	sub rcx, 1
	jne 210b
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10304]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vpaddq ymm20, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+8896], ymm19
	vmovdqu64 YMMWORD PTR [r11+9600], ymm20
	add r11, 32
	sub rcx, 1
	jne 211b
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+9600]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+10304]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+8896]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+22272]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4384]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+3680], ymm17
	add r11, 32
	sub rcx, 1
	jne 212b
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4384]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vpermq ymm18, ymm16, 177
	vpermq ymm19, ymm17, 78
	vmovdqu64 YMMWORD PTR [r11+5536], ymm18
	vmovdqu64 YMMWORD PTR [r11+5888], ymm19
	add r11, 32
	sub rcx, 1
	jne 213b
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+10304]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10304]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5888]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6592]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 232
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpermq ymm30, ymm17, 132
	vpaddq ymm20 {k7}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm18, 232
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpermq ymm30, ymm19, 132
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 237
	vpaddq ymm22 {k6}, ymm22, ymm30
	vpermq ymm30, ymm17, 212
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpxorq ymm23, ymm23, ymm23
	vpermq ymm30, ymm18, 237
	vpaddq ymm23 {k6}, ymm23, ymm30
	vpermq ymm30, ymm19, 212
	vpaddq ymm23 {k7}, ymm23, ymm30
	vmovdqu64 YMMWORD PTR [r11+4032], ymm20
	vmovdqu64 YMMWORD PTR [r11+5536], ymm21
	vmovdqu64 YMMWORD PTR [r11+6240], ymm22
	vmovdqu64 YMMWORD PTR [r11+3680], ymm23
	add r11, 32
	sub rcx, 1
	jne 214b
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_sub2_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+6592], ymm17
	add r11, 32
	sub rcx, 1
	jne 215b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ca_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6592]
	vpermq ymm18, ymm16, 177
	vpermq ymm19, ymm17, 78
	vmovdqu64 YMMWORD PTR [r11+6944], ymm18
	vmovdqu64 YMMWORD PTR [r11+7296], ymm19
	add r11, 32
	sub rcx, 1
	jne 216b
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6944]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4032]
	vmovdqu64 ymm18, YMMWORD PTR [r11+7296]
	vpaddq ymm19, ymm16, ymm17
	vpermq ymm20, ymm18, 136
	vmovdqu64 YMMWORD PTR [r11+3680], ymm19
	vmovdqu64 YMMWORD PTR [r11+4032], ymm20
	add r11, 32
	sub rcx, 1
	jne 217b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7296]
	vpermq ymm18, ymm16, 136
	vpermq ymm19, ymm17, 221
	vpermq ymm20, ymm16, 221
	vmovdqu64 YMMWORD PTR [r11+5536], ymm18
	vmovdqu64 YMMWORD PTR [r11+6240], ymm19
	vmovdqu64 YMMWORD PTR [r11+6592], ymm20
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_sub3_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+6944], ymm17
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8544]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_sub3_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6944]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4032]
	vpermq ymm18, ymm16, 177
	vpermq ymm19, ymm17, 177
	vmovdqu64 YMMWORD PTR [r11+5536], ymm18
	vmovdqu64 YMMWORD PTR [r11+5888], ymm19
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5536]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vpaddq ymm20, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+6240], ymm19
	vmovdqu64 YMMWORD PTR [r11+6592], ymm20
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6240]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+3680], ymm17
	add r11, 32
	sub rcx, 1
	jne 222b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+7296], ymm19
	add r11, 32
	sub rcx, 1
	jne 223b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6240]
	vmovdqa64 ymm20, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm20, ymm20, ymm30
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpsubq ymm20, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vmovdqa64 ymm30, ymm19
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+8192], ymm20
	vmovdqu64 YMMWORD PTR [r11+3680], ymm21
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+8192]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6592]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+3680], ymm19
	add r11, 32
	sub rcx, 1
	jne 225b
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7296]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6944]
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
	jne 226b
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm17, YMMWORD PTR [r11+5888]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+6592], ymm19
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_sub2_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_dsub_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+3680]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+6240]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+3680]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_add_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+4384]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
228:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4384]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3328]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
	vpxorq ymm19, ymm19, ymm19
	vpsllq ymm30, ymm16, 1
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm17, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpermq ymm30, ymm18, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k4}, ymm19, ymm30
	vpsubq ymm19 {k3}, ymm19, QWORD PTR [r11+3680]{1to4}
	vmovdqu64 YMMWORD PTR [r11+5536], ymm19
	add r11, 32
	sub rcx, 1
	jne 228b
	lea r8, QWORD PTR [rdi+5536]
	call {vg_p521_carry_r_ifma}
	mov r10, rdi
	add r10, 2560
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1144
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 920
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -920
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1216
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	xor eax, eax
	cmp rax, -1
	adc rsi, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rsi, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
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
