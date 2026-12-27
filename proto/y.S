.intel_syntax noprefix
.text
.globl s_mul_base
.p2align 6
s_mul_base:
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
120:
	call p_vg_p521_tree_leaf_ifma
	add r15, 704
	sub r13, 1
	jne 120b
	add rbx, 4
	mov r13d, 10
121:
	call p_vg_p521_tree_leaf_ifma
	add r15, 704
	sub r13, 1
	jne 121b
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
	lea rdx, QWORD PTR [rdi+32768]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+33120]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+33472]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+12416]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+33824]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+13824]
	lea r9, QWORD PTR [rdi+14528]
	lea rdx, QWORD PTR [rdi+34176]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+15936]
	lea rdx, QWORD PTR [rdi+34528]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+16640]
	lea r9, QWORD PTR [rdi+17344]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+18752]
	lea rdx, QWORD PTR [rdi+35232]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+19456]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+35584]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+21568]
	lea rdx, QWORD PTR [rdi+35936]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+21568]
	lea rdx, QWORD PTR [rdi+36288]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+21568]
	lea r9, QWORD PTR [rdi+20864]
	lea rdx, QWORD PTR [rdi+36640]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+21216]
	lea r9, QWORD PTR [rdi+21920]
	lea rdx, QWORD PTR [rdi+36992]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+21920]
	lea r9, QWORD PTR [rdi+21216]
	lea rdx, QWORD PTR [rdi+37344]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+19456]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+37696]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+20160]
	lea r9, QWORD PTR [rdi+19456]
	lea rdx, QWORD PTR [rdi+38048]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+19808]
	lea r9, QWORD PTR [rdi+20512]
	lea rdx, QWORD PTR [rdi+38400]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+20512]
	lea r9, QWORD PTR [rdi+19808]
	lea rdx, QWORD PTR [rdi+38752]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+18752]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+18752]
	lea r9, QWORD PTR [rdi+18048]
	lea rdx, QWORD PTR [rdi+39456]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+18400]
	lea r9, QWORD PTR [rdi+19104]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+19104]
	lea r9, QWORD PTR [rdi+18400]
	lea rdx, QWORD PTR [rdi+40160]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+16640]
	lea r9, QWORD PTR [rdi+17344]
	lea rdx, QWORD PTR [rdi+40512]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+17344]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+40864]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+16992]
	lea r9, QWORD PTR [rdi+17696]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+17696]
	lea r9, QWORD PTR [rdi+16992]
	lea rdx, QWORD PTR [rdi+41568]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+15936]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+15936]
	lea r9, QWORD PTR [rdi+15232]
	lea rdx, QWORD PTR [rdi+42272]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+15584]
	lea r9, QWORD PTR [rdi+16288]
	lea rdx, QWORD PTR [rdi+42624]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+16288]
	lea r9, QWORD PTR [rdi+15584]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+13824]
	lea r9, QWORD PTR [rdi+14528]
	lea rdx, QWORD PTR [rdi+43328]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+14528]
	lea r9, QWORD PTR [rdi+13824]
	lea rdx, QWORD PTR [rdi+43680]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+14176]
	lea r9, QWORD PTR [rdi+14880]
	lea rdx, QWORD PTR [rdi+44032]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+14880]
	lea r9, QWORD PTR [rdi+14176]
	lea rdx, QWORD PTR [rdi+44384]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+12416]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+44736]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+13120]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+45088]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+12768]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+45440]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+13472]
	lea r9, QWORD PTR [rdi+12768]
	lea rdx, QWORD PTR [rdi+45792]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+46144]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+11008]
	lea rdx, QWORD PTR [rdi+46496]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+11360]
	lea r9, QWORD PTR [rdi+12064]
	lea rdx, QWORD PTR [rdi+46848]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+12064]
	lea r9, QWORD PTR [rdi+11360]
	lea rdx, QWORD PTR [rdi+47200]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+10304]
	lea rdx, QWORD PTR [rdi+47552]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+10304]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+47904]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+10656]
	lea rdx, QWORD PTR [rdi+48256]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+10656]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+48608]
	call p_vg_p521_add3_ifma
	lea r8, QWORD PTR [rdi+8896]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+48960]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+8544]
	lea r9, QWORD PTR [rdi+9248]
	lea rdx, QWORD PTR [rdi+49312]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+8544]
	lea rdx, QWORD PTR [rdi+49664]
	call p_vg_p521_add3_ifma
	lea r8, [rdi+33120]
	lea r9, [rdi+32768]
	lea rdx, [rdi+50016]
	lea r12, [rdi+37696]
	lea r13, [rdi+36288]
	lea r14, [rdi+50368]
	call s_pair_ca
	lea r8, [rdi+50016]
	lea r9, [rdi+33472]
	lea rdx, [rdi+37696]
	lea r12, [rdi+50368]
	lea r13, [rdi+39104]
	lea r14, [rdi+23328]
	call s_pair
	lea r8, [rdi+37696]
	lea r9, [rdi+33824]
	lea rdx, [rdi+39104]
	lea r12, [rdi+23328]
	lea r13, [rdi+40512]
	lea r14, [rdi+33472]
	call s_pair
	lea r8, [rdi+39104]
	lea r9, [rdi+34176]
	lea rdx, [rdi+40512]
	lea r12, [rdi+33472]
	lea r13, [rdi+41920]
	lea r14, [rdi+33824]
	call s_pair
	lea r8, [rdi+40512]
	lea r9, [rdi+34528]
	lea rdx, [rdi+41920]
	lea r12, [rdi+33472]
	lea r13, [rdi+40512]
	lea r14, [rdi+34176]
	call s_pair
	lea r8, [rdi+41920]
	lea r9, [rdi+34880]
	lea rdx, [rdi+40512]
	lea r12, [rdi+23328]
	lea r13, [rdi+41920]
	lea r14, [rdi+33472]
	call s_pair
	lea r8, [rdi+40512]
	lea r9, [rdi+35232]
	lea rdx, [rdi+41920]
	lea r12, [rdi+50368]
	lea r13, [rdi+40512]
	lea r14, [rdi+34880]
	call s_pair
	lea r8, [rdi+41920]
	lea r9, [rdi+35584]
	lea rdx, [rdi+40512]
	lea r12, [rdi+41920]
	lea r13, [rdi+36288]
	lea r14, [rdi+50368]
	call s_pair
	lea r8, [rdi+40512]
	lea r9, [rdi+35936]
	lea rdx, [rdi+22272]
	lea r12, [rdi+40512]
	lea r13, [rdi+36992]
	lea r14, [rdi+41920]
	call s_pair_cb
	lea r8, [rdi+22272]
	lea r9, [rdi+22272]
	lea rdx, [rdi+22624]
	lea r12, [rdi+41920]
	lea r13, [rdi+41920]
	lea r14, [rdi+40512]
	call s_pair
	lea r8, [rdi+22624]
	lea r9, [rdi+22272]
	lea rdx, [rdi+22976]
	lea r12, [rdi+22624]
	lea r13, [rdi+36640]
	lea r14, [rdi+23680]
	call s_pair
	lea r8, QWORD PTR [rdi+23680]
	lea r9, QWORD PTR [rdi+40512]
	lea rdx, QWORD PTR [rdi+21568]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+23680]
	lea r9, QWORD PTR [rdi+21568]
	lea rdx, QWORD PTR [rdi+40512]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+41920]
	lea r9, [rdi+40512]
	lea rdx, [rdi+36640]
	lea r12, [rdi+22976]
	lea r13, [rdi+37344]
	lea r14, [rdi+20864]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+20864]
	lea r9, QWORD PTR [rdi+36640]
	lea rdx, QWORD PTR [rdi+21216]
	call p_vg_p521_add_ifma
	lea r8, [rdi+22624]
	lea r9, [rdi+38048]
	lea rdx, [rdi+36640]
	lea r12, [rdi+50368]
	lea r13, [rdi+38400]
	lea r14, [rdi+40512]
	call s_pair_cb
	lea r8, [rdi+40512]
	lea r9, [rdi+40512]
	lea rdx, [rdi+50368]
	lea r12, [rdi+22976]
	lea r13, [rdi+38752]
	lea r14, [rdi+38400]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+50368]
	lea rdx, QWORD PTR [rdi+20160]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+50368]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+40512]
	lea r9, [rdi+50368]
	lea rdx, [rdi+19456]
	lea r12, [rdi+22624]
	lea r13, [rdi+39456]
	lea r14, [rdi+36640]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38400]
	lea r9, QWORD PTR [rdi+19456]
	lea rdx, QWORD PTR [rdi+19808]
	call p_vg_p521_add_ifma
	lea r8, [rdi+34880]
	lea r9, [rdi+39808]
	lea rdx, [rdi+38400]
	lea r12, [rdi+22976]
	lea r13, [rdi+40160]
	lea r14, [rdi+50368]
	call s_pair_cb
	lea r8, [rdi+38400]
	lea r9, [rdi+38400]
	lea rdx, [rdi+34880]
	lea r12, [rdi+22624]
	lea r13, [rdi+40864]
	lea r14, [rdi+40160]
	call s_pair
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+34880]
	lea rdx, QWORD PTR [rdi+18048]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+18048]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+38400]
	lea r9, [rdi+34880]
	lea rdx, [rdi+36640]
	lea r12, [rdi+33472]
	lea r13, [rdi+41216]
	lea r14, [rdi+40864]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+50368]
	lea r9, QWORD PTR [rdi+36640]
	lea rdx, QWORD PTR [rdi+18400]
	call p_vg_p521_add_ifma
	lea r8, [rdi+40864]
	lea r9, [rdi+40864]
	lea rdx, [rdi+36640]
	lea r12, [rdi+22976]
	lea r13, [rdi+41568]
	lea r14, [rdi+50368]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+36640]
	lea rdx, QWORD PTR [rdi+16640]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+7296]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+40864]
	lea r9, [rdi+7296]
	lea rdx, [rdi+40160]
	lea r12, [rdi+22624]
	lea r13, [rdi+42272]
	lea r14, [rdi+36640]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+50368]
	lea r9, QWORD PTR [rdi+40160]
	lea rdx, QWORD PTR [rdi+16992]
	call p_vg_p521_add_ifma
	lea r8, [rdi+34176]
	lea r9, [rdi+42624]
	lea rdx, [rdi+40160]
	lea r12, [rdi+22976]
	lea r13, [rdi+42976]
	lea r14, [rdi+50368]
	call s_pair_cb
	lea r8, [rdi+40160]
	lea r9, [rdi+40160]
	lea rdx, [rdi+34176]
	lea r12, [rdi+33824]
	lea r13, [rdi+39104]
	lea r14, [rdi+42976]
	call s_pair
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+34176]
	lea rdx, QWORD PTR [rdi+15232]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+15232]
	lea rdx, QWORD PTR [rdi+34176]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+40160]
	lea r9, [rdi+34176]
	lea rdx, [rdi+36640]
	lea r12, [rdi+33824]
	lea r13, [rdi+43328]
	lea r14, [rdi+39104]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+50368]
	lea r9, QWORD PTR [rdi+36640]
	lea rdx, QWORD PTR [rdi+6592]
	call p_vg_p521_add_ifma
	lea r8, [rdi+22624]
	lea r9, [rdi+43680]
	lea rdx, [rdi+36640]
	lea r12, [rdi+42976]
	lea r13, [rdi+44032]
	lea r14, [rdi+50368]
	call s_pair_cb
	lea r8, [rdi+50368]
	lea r9, [rdi+50368]
	lea rdx, [rdi+42976]
	lea r12, [rdi+22976]
	lea r13, [rdi+44384]
	lea r14, [rdi+44032]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+13824]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+36640]
	lea r9, QWORD PTR [rdi+13824]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+50368]
	lea r9, [rdi+42976]
	lea rdx, [rdi+36640]
	lea r12, [rdi+39104]
	lea r13, [rdi+37696]
	lea r14, [rdi+44384]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+44032]
	lea r9, QWORD PTR [rdi+36640]
	lea rdx, QWORD PTR [rdi+5888]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39104]
	lea r9, [rdi+44736]
	lea rdx, [rdi+36640]
	lea r12, [rdi+22624]
	lea r13, [rdi+45088]
	lea r14, [rdi+44032]
	call s_pair
	lea r8, [rdi+44384]
	lea r9, [rdi+45440]
	lea rdx, [rdi+39104]
	lea r12, [rdi+22976]
	lea r13, [rdi+45792]
	lea r14, [rdi+45088]
	call s_pair_cb
	lea r8, [rdi+39104]
	lea r9, [rdi+39104]
	lea rdx, [rdi+44384]
	lea r12, [rdi+36640]
	lea r13, [rdi+50016]
	lea r14, [rdi+45792]
	call s_pair
	lea r8, QWORD PTR [rdi+44032]
	lea r9, QWORD PTR [rdi+44384]
	lea rdx, QWORD PTR [rdi+12416]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+44032]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+44384]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+39104]
	lea r9, [rdi+44384]
	lea rdx, [rdi+44032]
	lea r12, [rdi+36640]
	lea r13, [rdi+46144]
	lea r14, [rdi+50016]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+45088]
	lea r9, QWORD PTR [rdi+44032]
	lea rdx, QWORD PTR [rdi+5536]
	call p_vg_p521_add_ifma
	lea r8, [rdi+22624]
	lea r9, [rdi+46496]
	lea rdx, [rdi+44032]
	lea r12, [rdi+45792]
	lea r13, [rdi+46848]
	lea r14, [rdi+45088]
	call s_pair_cb
	lea r8, [rdi+45088]
	lea r9, [rdi+45088]
	lea rdx, [rdi+45792]
	lea r12, [rdi+22976]
	lea r13, [rdi+47200]
	lea r14, [rdi+46848]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+44032]
	lea r9, QWORD PTR [rdi+45792]
	lea rdx, QWORD PTR [rdi+11008]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+44032]
	lea r9, QWORD PTR [rdi+11008]
	lea rdx, QWORD PTR [rdi+6944]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+45088]
	lea r9, [rdi+6944]
	lea rdx, [rdi+44032]
	lea r12, [rdi+50016]
	lea r13, [rdi+32768]
	lea r14, [rdi+45792]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+46848]
	lea r9, QWORD PTR [rdi+44032]
	lea rdx, QWORD PTR [rdi+11360]
	call p_vg_p521_add_ifma
	lea r8, [rdi+50016]
	lea r9, [rdi+47552]
	lea rdx, [rdi+44032]
	lea r12, [rdi+22624]
	lea r13, [rdi+47904]
	lea r14, [rdi+46848]
	call s_pair
	lea r8, [rdi+45792]
	lea r9, [rdi+48256]
	lea rdx, [rdi+50016]
	lea r12, [rdi+22976]
	lea r13, [rdi+48608]
	lea r14, [rdi+47904]
	call s_pair_cb
	lea r8, [rdi+50016]
	lea r9, [rdi+50016]
	lea rdx, [rdi+45792]
	lea r12, [rdi+22624]
	lea r13, [rdi+48960]
	lea r14, [rdi+48608]
	call s_pair
	lea r8, QWORD PTR [rdi+46848]
	lea r9, QWORD PTR [rdi+45792]
	lea rdx, QWORD PTR [rdi+9600]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+46848]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+45792]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+50016]
	lea r9, [rdi+45792]
	lea rdx, [rdi+46848]
	lea r12, [rdi+44032]
	lea r13, [rdi+49312]
	lea r14, [rdi+48960]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+47904]
	lea r9, QWORD PTR [rdi+46848]
	lea rdx, QWORD PTR [rdi+4384]
	call p_vg_p521_add_ifma
	lea r8, [rdi+48960]
	lea r9, [rdi+48960]
	lea rdx, [rdi+46848]
	lea r12, [rdi+22976]
	lea r13, [rdi+49664]
	lea r14, [rdi+3680]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+48608]
	lea r9, QWORD PTR [rdi+46848]
	lea rdx, QWORD PTR [rdi+8192]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+48608]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+46848]
	call p_vg_p521_dsub_ifma
	lea r8, QWORD PTR [rdi+48960]
	lea r9, QWORD PTR [rdi+46848]
	lea rdx, QWORD PTR [rdi+6240]
	call p_vg_p521_mul_cb_ifma
	lea r8, QWORD PTR [rdi+3680]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+4032]
	call p_vg_p521_add_ifma
	mov r10, rdi
	add r10, 2560
	mov ebx, 40
	mov r15, rdi
	add r15, 8544
	call p_vg_p521_tree_leaf_ifma
	mov ebx, 84
	mov r15, rdi
	add r15, 9952
	call p_vg_p521_tree_leaf_ifma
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
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
122:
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
	vmovdqu64 YMMWORD PTR [r11+32768], ymm18
	add r11, 32
	sub rcx, 1
	jne 122b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
123:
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
	vmovdqu64 YMMWORD PTR [r11+33120], ymm18
	add r11, 32
	sub rcx, 1
	jne 123b
	lea r8, QWORD PTR [rdi+8192]
	lea r9, QWORD PTR [rdi+9600]
	lea rdx, QWORD PTR [rdi+33472]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+33824]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+34176]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+34528]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+18048]
	lea r9, QWORD PTR [rdi+20160]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+20160]
	lea r9, QWORD PTR [rdi+18048]
	lea rdx, QWORD PTR [rdi+35232]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+18400]
	lea r9, QWORD PTR [rdi+19808]
	lea rdx, QWORD PTR [rdi+35584]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+19808]
	lea r9, QWORD PTR [rdi+18400]
	lea rdx, QWORD PTR [rdi+35936]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+15232]
	lea r9, QWORD PTR [rdi+16640]
	lea rdx, QWORD PTR [rdi+36288]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+16640]
	lea r9, QWORD PTR [rdi+15232]
	lea rdx, QWORD PTR [rdi+36640]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+16992]
	lea rdx, QWORD PTR [rdi+36992]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+16992]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+37344]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+11008]
	lea r9, QWORD PTR [rdi+12416]
	lea rdx, QWORD PTR [rdi+37696]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+12416]
	lea r9, QWORD PTR [rdi+11008]
	lea rdx, QWORD PTR [rdi+38048]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+11360]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+38400]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+11360]
	lea rdx, QWORD PTR [rdi+38752]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+8192]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4384]
	lea rdx, QWORD PTR [rdi+39456]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+4384]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_add_ifma
	lea r8, [rdi+8544]
	lea r9, [rdi+22624]
	lea rdx, [rdi+40160]
	lea r12, [rdi+22976]
	lea r13, [rdi+32768]
	lea r14, [rdi+40512]
	call s_pair_cb
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
124:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+40160]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+32768], ymm19
	add r11, 32
	sub rcx, 1
	jne 124b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
127:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13824]
	vmovdqu64 ymm17, YMMWORD PTR [r11+40160]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+40864], ymm19
	add r11, 32
	sub rcx, 1
	jne 127b
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+13824]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+40512]
	lea rdx, QWORD PTR [rdi+40160]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+40512]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+41568]
	call p_vg_p521_add_ifma
	lea r8, [rdi+9952]
	lea r9, [rdi+22624]
	lea rdx, [rdi+22624]
	lea r12, [rdi+22976]
	lea r13, [rdi+33120]
	lea r14, [rdi+22976]
	call s_pair_cb
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
125:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21568]
	vmovdqu64 ymm17, YMMWORD PTR [r11+22624]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+33120], ymm19
	add r11, 32
	sub rcx, 1
	jne 125b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
126:
	vmovdqu64 ymm16, YMMWORD PTR [r11+21568]
	vmovdqu64 ymm17, YMMWORD PTR [r11+22624]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vpaddq ymm20, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+40512], ymm19
	vmovdqu64 YMMWORD PTR [r11+41920], ymm20
	add r11, 32
	sub rcx, 1
	jne 126b
	lea r8, QWORD PTR [rdi+21216]
	lea r9, QWORD PTR [rdi+22976]
	lea rdx, QWORD PTR [rdi+42272]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+22976]
	lea r9, QWORD PTR [rdi+21216]
	lea rdx, QWORD PTR [rdi+42624]
	call p_vg_p521_add_ifma
	lea r8, [rdi+33824]
	lea r9, [rdi+33472]
	lea rdx, [rdi+42976]
	lea r12, [rdi+40512]
	lea r13, [rdi+34880]
	lea r14, [rdi+43328]
	call s_pair_ca_cb
	lea r8, [rdi+42976]
	lea r9, [rdi+32768]
	lea rdx, [rdi+34880]
	lea r12, [rdi+43328]
	lea r13, [rdi+36288]
	lea r14, [rdi+33824]
	call s_pair_cb
	lea r8, [rdi+34880]
	lea r9, [rdi+34176]
	lea rdx, [rdi+32768]
	lea r12, [rdi+43328]
	lea r13, [rdi+34880]
	lea r14, [rdi+36288]
	call s_pair_cb
	lea r8, [rdi+32768]
	lea r9, [rdi+34528]
	lea rdx, [rdi+34880]
	lea r12, [rdi+32768]
	lea r13, [rdi+40512]
	lea r14, [rdi+43328]
	call s_pair_cb
	lea r8, [rdi+34880]
	lea r9, [rdi+33120]
	lea rdx, [rdi+9952]
	lea r12, [rdi+34880]
	lea r13, [rdi+42272]
	lea r14, [rdi+32768]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+9952]
	lea r9, QWORD PTR [rdi+9952]
	lea rdx, QWORD PTR [rdi+42272]
	call p_vg_p521_add_ifma
	lea r8, [rdi+34880]
	lea r9, [rdi+34880]
	lea rdx, [rdi+33120]
	lea r12, [rdi+32768]
	lea r13, [rdi+32768]
	lea r14, [rdi+40512]
	call s_pair_ca
	lea r8, [rdi+33120]
	lea r9, [rdi+9952]
	lea rdx, [rdi+10656]
	lea r12, [rdi+33120]
	lea r13, [rdi+41920]
	lea r14, [rdi+34880]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+34880]
	lea r9, QWORD PTR [rdi+40512]
	lea rdx, QWORD PTR [rdi+13120]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+34880]
	lea r9, QWORD PTR [rdi+13120]
	lea rdx, QWORD PTR [rdi+40512]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+32768]
	lea r9, [rdi+40512]
	lea rdx, [rdi+34880]
	lea r12, [rdi+10656]
	lea r13, [rdi+42624]
	lea r14, [rdi+41920]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+41920]
	lea r9, QWORD PTR [rdi+34880]
	lea rdx, QWORD PTR [rdi+12064]
	call p_vg_p521_add_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
129:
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
	vmovdqu64 YMMWORD PTR [r11+41920], ymm18
	add r11, 32
	sub rcx, 1
	jne 129b
	lea r8, [rdi+33120]
	lea r9, [rdi+35232]
	lea rdx, [rdi+34880]
	lea r12, [rdi+43328]
	lea r13, [rdi+35584]
	lea r14, [rdi+40512]
	call s_pair_cb
	lea r8, [rdi+40512]
	lea r9, [rdi+40512]
	lea rdx, [rdi+43328]
	lea r12, [rdi+10656]
	lea r13, [rdi+35936]
	lea r14, [rdi+35584]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+34880]
	lea r9, QWORD PTR [rdi+43328]
	lea rdx, QWORD PTR [rdi+13472]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+34880]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+43328]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+40512]
	lea r9, [rdi+43328]
	lea rdx, [rdi+34880]
	lea r12, [rdi+33120]
	lea r13, [rdi+36640]
	lea r14, [rdi+35936]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+35584]
	lea r9, QWORD PTR [rdi+34880]
	lea rdx, QWORD PTR [rdi+11712]
	call p_vg_p521_add_ifma
	lea r8, [rdi+36288]
	lea r9, [rdi+36992]
	lea rdx, [rdi+12768]
	lea r12, [rdi+10656]
	lea r13, [rdi+37344]
	lea r14, [rdi+34880]
	call s_pair_cb
	lea r8, [rdi+12768]
	lea r9, [rdi+12768]
	lea rdx, [rdi+36288]
	lea r12, [rdi+33824]
	lea r13, [rdi+42976]
	lea r14, [rdi+37344]
	call s_pair
	lea r8, QWORD PTR [rdi+35936]
	lea r9, QWORD PTR [rdi+36288]
	lea rdx, QWORD PTR [rdi+14176]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+35936]
	lea r9, QWORD PTR [rdi+14176]
	lea rdx, QWORD PTR [rdi+36288]
	call p_vg_p521_dsub_ifma
	lea r8, QWORD PTR [rdi+14176]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+35936]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+14176]
	lea r9, QWORD PTR [rdi+13472]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+13472]
	lea r9, QWORD PTR [rdi+14176]
	lea rdx, QWORD PTR [rdi+36992]
	call p_vg_p521_add_ifma
	lea r8, [rdi+12768]
	lea r9, [rdi+36288]
	lea rdx, [rdi+35584]
	lea r12, [rdi+33824]
	lea r13, [rdi+40864]
	lea r14, [rdi+43328]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+34880]
	lea r9, QWORD PTR [rdi+35584]
	lea rdx, QWORD PTR [rdi+36288]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+36288]
	lea r9, QWORD PTR [rdi+11712]
	lea rdx, QWORD PTR [rdi+35584]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+11712]
	lea r9, QWORD PTR [rdi+36288]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_add_ifma
	lea r8, [rdi+33120]
	lea r9, [rdi+41216]
	lea rdx, [rdi+36288]
	lea r12, [rdi+37344]
	lea r13, [rdi+40160]
	lea r14, [rdi+33824]
	call s_pair_cb
	lea r8, [rdi+33824]
	lea r9, [rdi+33824]
	lea rdx, [rdi+37344]
	lea r12, [rdi+10656]
	lea r13, [rdi+41568]
	lea r14, [rdi+40160]
	call s_pair
	lea r8, QWORD PTR [rdi+36288]
	lea r9, QWORD PTR [rdi+37344]
	lea rdx, QWORD PTR [rdi+41568]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+36288]
	lea r9, QWORD PTR [rdi+41568]
	lea rdx, QWORD PTR [rdi+37344]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+33824]
	lea r9, [rdi+37344]
	lea rdx, [rdi+36288]
	lea r12, [rdi+43328]
	lea r13, [rdi+33472]
	lea r14, [rdi+41216]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+36288]
	lea rdx, QWORD PTR [rdi+37344]
	call p_vg_p521_add_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
128:
	vmovdqu64 ymm16, YMMWORD PTR [r11+37344]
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
	vmovdqu64 YMMWORD PTR [r11+36288], ymm18
	add r11, 32
	sub rcx, 1
	jne 128b
	lea r8, [rdi+43328]
	lea r9, [rdi+37696]
	lea rdx, [rdi+37344]
	lea r12, [rdi+33120]
	lea r13, [rdi+38048]
	lea r14, [rdi+40160]
	call s_pair_cb
	lea r8, [rdi+41216]
	lea r9, [rdi+38400]
	lea rdx, [rdi+43328]
	lea r12, [rdi+10656]
	lea r13, [rdi+38752]
	lea r14, [rdi+38048]
	call s_pair_cb
	lea r8, [rdi+43328]
	lea r9, [rdi+43328]
	lea rdx, [rdi+41216]
	lea r12, [rdi+33120]
	lea r13, [rdi+39104]
	lea r14, [rdi+38752]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+41216]
	lea rdx, QWORD PTR [rdi+33120]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+33120]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+43328]
	lea r9, [rdi+41216]
	lea rdx, [rdi+40160]
	lea r12, [rdi+37344]
	lea r13, [rdi+39456]
	lea r14, [rdi+39104]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38048]
	lea r9, QWORD PTR [rdi+40160]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39104]
	lea r9, [rdi+39104]
	lea rdx, [rdi+40160]
	lea r12, [rdi+10656]
	lea r13, [rdi+39808]
	lea r14, [rdi+38048]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+40160]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+40160]
	call p_vg_p521_dsub_ifma
	lea r8, QWORD PTR [rdi+39808]
	lea r9, QWORD PTR [rdi+33120]
	lea rdx, QWORD PTR [rdi+38752]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+33120]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+43328]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39104]
	lea r9, [rdi+40160]
	lea rdx, [rdi+39808]
	lea r12, [rdi+35936]
	lea r13, [rdi+38752]
	lea r14, [rdi+33120]
	call s_pair_ca_cb
	lea r8, QWORD PTR [rdi+38048]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+40160]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+33120]
	lea r9, QWORD PTR [rdi+33120]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+40160]
	lea r9, QWORD PTR [rdi+41216]
	lea rdx, QWORD PTR [rdi+38048]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+41216]
	lea r9, QWORD PTR [rdi+40160]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+33120]
	lea r9, QWORD PTR [rdi+33120]
	lea rdx, QWORD PTR [rdi+40160]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39808]
	lea r9, [rdi+39808]
	lea rdx, [rdi+41216]
	lea r12, [rdi+35584]
	lea r13, [rdi+38752]
	lea r14, [rdi+35936]
	call s_pair_ca_cb
	lea r8, [rdi+41216]
	lea r9, [rdi+33120]
	lea rdx, [rdi+39808]
	lea r12, [rdi+41216]
	lea r13, [rdi+36992]
	lea r14, [rdi+38752]
	call s_pair_cb
	lea r8, [rdi+35936]
	lea r9, [rdi+35936]
	lea rdx, [rdi+33120]
	lea r12, [rdi+39808]
	lea r13, [rdi+34880]
	lea r14, [rdi+36992]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+33120]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+34880]
	lea rdx, QWORD PTR [rdi+33120]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+35936]
	lea r9, [rdi+33120]
	lea rdx, [rdi+38752]
	lea r12, [rdi+41216]
	lea r13, [rdi+43328]
	lea r14, [rdi+35584]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+33120]
	call p_vg_p521_add_ifma
	lea r8, [rdi+38048]
	lea r9, [rdi+42976]
	lea rdx, [rdi+38752]
	lea r12, [rdi+39808]
	lea r13, [rdi+39104]
	lea r14, [rdi+36992]
	call s_pair_ca_cb
	lea r8, [rdi+38752]
	lea r9, [rdi+38752]
	lea rdx, [rdi+39104]
	lea r12, [rdi+41216]
	lea r13, [rdi+41568]
	lea r14, [rdi+9248]
	call s_pair
	lea r8, QWORD PTR [rdi+35584]
	lea r9, QWORD PTR [rdi+39104]
	lea rdx, QWORD PTR [rdi+41568]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+35584]
	lea r9, QWORD PTR [rdi+41568]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_dsub_ifma
	lea r8, QWORD PTR [rdi+9248]
	lea r9, QWORD PTR [rdi+41568]
	lea rdx, QWORD PTR [rdi+35584]
	call p_vg_p521_add_ifma
	lea r8, [rdi+38752]
	lea r9, [rdi+39104]
	lea rdx, [rdi+38048]
	lea r12, [rdi+39808]
	lea r13, [rdi+36288]
	lea r14, [rdi+42976]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+38048]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+39104]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+38048]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+39104]
	lea rdx, QWORD PTR [rdi+36992]
	call p_vg_p521_add_ifma
	lea r8, [rdi+41216]
	lea r9, [rdi+13120]
	lea rdx, [rdi+39104]
	lea r12, [rdi+39808]
	lea r13, [rdi+41920]
	lea r14, [rdi+42976]
	call s_pair_cb
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+41568]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9248]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqu64 ymm19, YMMWORD PTR [r11+34880]
	vmovdqu64 ymm20, YMMWORD PTR [r11+39104]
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
	vmovdqu64 YMMWORD PTR [r11+39808], ymm21
	vmovdqu64 YMMWORD PTR [r11+41216], ymm22
	add r11, 32
	sub rcx, 1
	jne 1210b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+34880]
	vmovdqu64 ymm17, YMMWORD PTR [r11+39104]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vpaddq ymm20, ymm17, ymm16
	vmovdqu64 YMMWORD PTR [r11+8896], ymm19
	vmovdqu64 YMMWORD PTR [r11+41568], ymm20
	add r11, 32
	sub rcx, 1
	jne 1211b
	lea r8, QWORD PTR [rdi+33120]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+33120]
	lea rdx, QWORD PTR [rdi+34880]
	call p_vg_p521_add_ifma
	lea r8, [rdi+41216]
	lea r9, [rdi+39808]
	lea rdx, [rdi+42976]
	lea r12, [rdi+39104]
	lea r13, [rdi+39808]
	lea r14, [rdi+33120]
	call s_pair_ca_cb
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39104]
	lea r9, [rdi+39104]
	lea rdx, [rdi+39808]
	lea r12, [rdi+33120]
	lea r13, [rdi+33120]
	lea r14, [rdi+41920]
	call s_pair_ca
	lea r8, [rdi+39808]
	lea r9, [rdi+42976]
	lea rdx, [rdi+39104]
	lea r12, [rdi+39808]
	lea r13, [rdi+41568]
	lea r14, [rdi+9600]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+41920]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+9600]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+33120]
	lea r9, [rdi+41920]
	lea rdx, [rdi+41568]
	lea r12, [rdi+39104]
	lea r13, [rdi+34880]
	lea r14, [rdi+38752]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+41568]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39808]
	lea r9, [rdi+35584]
	lea rdx, [rdi+38752]
	lea r12, [rdi+38048]
	lea r13, [rdi+8896]
	lea r14, [rdi+41568]
	call s_pair_ca_cb
	lea r8, [rdi+41568]
	lea r9, [rdi+41568]
	lea rdx, [rdi+39808]
	lea r12, [rdi+39104]
	lea r13, [rdi+36992]
	lea r14, [rdi+38048]
	call s_pair
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+39104]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+41568]
	lea r9, [rdi+39808]
	lea rdx, [rdi+38752]
	lea r12, [rdi+22272]
	lea r13, [rdi+42272]
	lea r14, [rdi+36992]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38048]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+40160]
	lea rdx, QWORD PTR [rdi+38752]
	call p_vg_p521_mul_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+41216]
	lea rdx, QWORD PTR [rdi+36992]
	call p_vg_p521_mul_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+36992]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+38752], ymm17
	add r11, 32
	sub rcx, 1
	jne 1212b
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_mul_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1213:
	vmovdqu64 ymm16, YMMWORD PTR [r11+36992]
	vmovdqu64 ymm17, YMMWORD PTR [r11+41216]
	vpermq ymm18, ymm16, 177
	vpermq ymm19, ymm17, 78
	vmovdqu64 YMMWORD PTR [r11+38752], ymm18
	vmovdqu64 YMMWORD PTR [r11+40160], ymm19
	add r11, 32
	sub rcx, 1
	jne 1213b
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+40160]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_mul_ifma
	lea r8, [rdi+36992]
	lea r9, [rdi+41216]
	lea rdx, [rdi+40160]
	lea r12, [rdi+41216]
	lea r13, [rdi+41216]
	lea r14, [rdi+38752]
	call s_pair
	lea r8, [rdi+38752]
	lea r9, [rdi+41216]
	lea rdx, [rdi+36992]
	lea r12, [rdi+38752]
	lea r13, [rdi+39104]
	lea r14, [rdi+38048]
	call s_pair
	lea r8, [rdi+36992]
	lea r9, [rdi+39808]
	lea rdx, [rdi+38752]
	lea r12, [rdi+41216]
	lea r13, [rdi+41216]
	lea r14, [rdi+39104]
	call s_pair
	lea r8, [rdi+39104]
	lea r9, [rdi+41216]
	lea rdx, [rdi+36992]
	lea r12, [rdi+39104]
	lea r13, [rdi+42976]
	lea r14, [rdi+10304]
	call s_pair
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+41920]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_mul_ifma
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+38048]
	vmovdqu64 ymm17, YMMWORD PTR [r11+10304]
	vmovdqu64 ymm18, YMMWORD PTR [r11+38752]
	vmovdqu64 ymm19, YMMWORD PTR [r11+39104]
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
	vmovdqu64 YMMWORD PTR [r11+41920], ymm20
	vmovdqu64 YMMWORD PTR [r11+41216], ymm21
	vmovdqu64 YMMWORD PTR [r11+42976], ymm22
	vmovdqu64 YMMWORD PTR [r11+36992], ymm23
	add r11, 32
	sub rcx, 1
	jne 1214b
	lea r8, QWORD PTR [rdi+41920]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_sub2_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+39104]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+38752], ymm17
	add r11, 32
	sub rcx, 1
	jne 1215b
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+41920]
	lea rdx, QWORD PTR [rdi+38048]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+41216]
	lea r9, QWORD PTR [rdi+36992]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+41216]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+39104]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_mul_ca_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+39104]
	vmovdqu64 ymm17, YMMWORD PTR [r11+41216]
	vpermq ymm18, ymm16, 177
	vpermq ymm19, ymm17, 78
	vmovdqu64 YMMWORD PTR [r11+38752], ymm18
	vmovdqu64 YMMWORD PTR [r11+36992], ymm19
	add r11, 32
	sub rcx, 1
	jne 1216b
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_mul_ifma
	lea r8, [rdi+41216]
	lea r9, [rdi+39104]
	lea rdx, [rdi+36992]
	lea r12, [rdi+41216]
	lea r13, [rdi+42976]
	lea r14, [rdi+38752]
	call s_pair
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+36992]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+36992]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_add_ifma
	lea r8, [rdi+41216]
	lea r9, [rdi+41216]
	lea rdx, [rdi+39104]
	lea r12, [rdi+38752]
	lea r13, [rdi+38752]
	lea r14, [rdi+39808]
	call s_pair_ca
	lea r8, [rdi+39104]
	lea r9, [rdi+36992]
	lea rdx, [rdi+41216]
	lea r12, [rdi+39104]
	lea r13, [rdi+38048]
	lea r14, [rdi+41568]
	call s_pair
	lea r8, QWORD PTR [rdi+41568]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+41568]
	lea r9, QWORD PTR [rdi+39104]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+38752]
	lea r9, [rdi+39808]
	lea rdx, [rdi+41568]
	lea r12, [rdi+41216]
	lea r13, [rdi+41920]
	lea r14, [rdi+36992]
	call s_pair_cb
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1217:
	vmovdqu64 ymm16, YMMWORD PTR [r11+36992]
	vmovdqu64 ymm17, YMMWORD PTR [r11+41568]
	vmovdqu64 ymm18, YMMWORD PTR [r11+39104]
	vpaddq ymm19, ymm16, ymm17
	vpermq ymm20, ymm18, 136
	vmovdqu64 YMMWORD PTR [r11+39808], ymm19
	vmovdqu64 YMMWORD PTR [r11+41216], ymm20
	add r11, 32
	sub rcx, 1
	jne 1217b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+39808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+39104]
	vpermq ymm18, ymm16, 136
	vpermq ymm19, ymm17, 221
	vpermq ymm20, ymm16, 221
	vmovdqu64 YMMWORD PTR [r11+36992], ymm18
	vmovdqu64 YMMWORD PTR [r11+41568], ymm19
	vmovdqu64 YMMWORD PTR [r11+38752], ymm20
	add r11, 32
	sub rcx, 1
	jne 1218b
	lea r8, QWORD PTR [rdi+41216]
	lea r9, QWORD PTR [rdi+41568]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_sub3_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+39808]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+39104], ymm17
	add r11, 32
	sub rcx, 1
	jne 1219b
	lea r8, QWORD PTR [rdi+41568]
	lea r9, QWORD PTR [rdi+41216]
	lea rdx, QWORD PTR [rdi+8544]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+41568]
	call p_vg_p521_sub3_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+36992]
	lea rdx, QWORD PTR [rdi+41216]
	call p_vg_p521_add_ifma
	lea r8, [rdi+39808]
	lea r9, [rdi+39104]
	lea rdx, [rdi+38752]
	lea r12, [rdi+41568]
	lea r13, [rdi+39104]
	lea r14, [rdi+36992]
	call s_pair_ca_cb
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+41568]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+38752]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_add_ifma
	lea r8, [rdi+41568]
	lea r9, [rdi+41568]
	lea rdx, [rdi+39808]
	lea r12, [rdi+36992]
	lea r13, [rdi+36992]
	lea r14, [rdi+41920]
	call s_pair_ca
	lea r8, [rdi+39808]
	lea r9, [rdi+38752]
	lea rdx, [rdi+41568]
	lea r12, [rdi+39808]
	lea r13, [rdi+8544]
	lea r14, [rdi+38048]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38048]
	lea r9, QWORD PTR [rdi+41920]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+38048]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+36992]
	lea r9, [rdi+41920]
	lea rdx, [rdi+38048]
	lea r12, [rdi+41568]
	lea r13, [rdi+41216]
	lea r14, [rdi+38752]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+38048]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_add_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+39808]
	vmovdqu64 ymm17, YMMWORD PTR [r11+41920]
	vpermq ymm18, ymm16, 177
	vpermq ymm19, ymm17, 177
	vmovdqu64 YMMWORD PTR [r11+38752], ymm18
	vmovdqu64 YMMWORD PTR [r11+38048], ymm19
	add r11, 32
	sub rcx, 1
	jne 1220b
	lea r8, [rdi+40160]
	lea r9, [rdi+42976]
	lea rdx, [rdi+41568]
	lea r12, [rdi+38048]
	lea r13, [rdi+38048]
	lea r14, [rdi+36992]
	call s_pair_ca
	lea r8, [rdi+41568]
	lea r9, [rdi+39104]
	lea rdx, [rdi+42976]
	lea r12, [rdi+36992]
	lea r13, [rdi+38752]
	lea r14, [rdi+40160]
	call s_pair
	lea r8, [rdi+42976]
	lea r9, [rdi+42976]
	lea rdx, [rdi+41568]
	lea r12, [rdi+36992]
	lea r13, [rdi+36992]
	lea r14, [rdi+39104]
	call s_pair
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+41568]
	vmovdqu64 ymm17, YMMWORD PTR [r11+38752]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vpaddq ymm20, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+36992], ymm19
	vmovdqu64 YMMWORD PTR [r11+41216], ymm20
	add r11, 32
	sub rcx, 1
	jne 1221b
	lea r8, [rdi+36992]
	lea r9, [rdi+41216]
	lea rdx, [rdi+41568]
	lea r12, [rdi+42976]
	lea r13, [rdi+38048]
	lea r14, [rdi+38752]
	call s_pair_ca_cb
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+41568]
	vpxorq ymm17, ymm17, ymm17
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm17, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+41216], ymm17
	add r11, 32
	sub rcx, 1
	jne 1222b
	lea r8, [rdi+41216]
	lea r9, [rdi+41216]
	lea rdx, [rdi+36992]
	lea r12, [rdi+38048]
	lea r13, [rdi+38048]
	lea r14, [rdi+42976]
	call s_pair_ca
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+40160]
	vmovdqu64 ymm17, YMMWORD PTR [r11+36992]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+41216], ymm19
	add r11, 32
	sub rcx, 1
	jne 1223b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+40160]
	vmovdqu64 ymm17, YMMWORD PTR [r11+36992]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqu64 ymm19, YMMWORD PTR [r11+41568]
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
	vmovdqu64 YMMWORD PTR [r11+35584], ymm20
	vmovdqu64 YMMWORD PTR [r11+42272], ymm21
	add r11, 32
	sub rcx, 1
	jne 1224b
	lea r8, [rdi+42272]
	lea r9, [rdi+35584]
	lea rdx, [rdi+8192]
	lea r12, [rdi+42976]
	lea r13, [rdi+38048]
	lea r14, [rdi+36992]
	call s_pair_ca_cb
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1225:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8192]
	vmovdqu64 ymm17, YMMWORD PTR [r11+39104]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm18, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm19, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+35584], ymm19
	add r11, 32
	sub rcx, 1
	jne 1225b
	lea r8, [rdi+42976]
	lea r9, [rdi+39808]
	lea rdx, [rdi+39104]
	lea r12, [rdi+36992]
	lea r13, [rdi+41920]
	lea r14, [rdi+5888]
	call s_pair
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+41216]
	vmovdqu64 ymm17, YMMWORD PTR [r11+39104]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3328]
	vmovdqa64 ymm19, ymm17
	vpermq ymm30, ymm18, 0
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19, ymm19, ymm30
	vpsubq ymm19, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+36992], ymm19
	add r11, 32
	sub rcx, 1
	jne 1226b
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+36992]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+39104]
	lea r9, QWORD PTR [rdi+41216]
	lea rdx, QWORD PTR [rdi+41920]
	call p_vg_p521_add_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+35584]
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
	jne 1227b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+35584]
	lea rdx, QWORD PTR [rdi+39104]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+36992]
	lea r9, QWORD PTR [rdi+36992]
	lea rdx, QWORD PTR [rdi+35584]
	call p_vg_p521_add_ifma
	lea r8, [rdi+42976]
	lea r9, [rdi+42976]
	lea rdx, [rdi+41216]
	lea r12, [rdi+6592]
	lea r13, [rdi+6592]
	lea r14, [rdi+39808]
	call s_pair_ca_cb
	lea r8, [rdi+41216]
	lea r9, [rdi+36992]
	lea rdx, [rdi+6240]
	lea r12, [rdi+41216]
	lea r13, [rdi+41920]
	lea r14, [rdi+42976]
	call s_pair_cb
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+39808]
	lea rdx, QWORD PTR [rdi+7296]
	call p_vg_p521_sub2_ifma
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+39808]
	call p_vg_p521_dsub_ifma
	lea r8, [rdi+6592]
	lea r9, [rdi+39808]
	lea rdx, [rdi+6944]
	lea r12, [rdi+6240]
	lea r13, [rdi+39104]
	lea r14, [rdi+42976]
	call s_pair_ca_cb
	lea r8, QWORD PTR [rdi+42976]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+3680]
	call p_vg_p521_add_ifma
	lea r8, QWORD PTR [rdi+38752]
	lea r9, QWORD PTR [rdi+35584]
	lea rdx, QWORD PTR [rdi+42976]
	call p_vg_p521_mul_cb_ifma
	lea r8, [rdi+42976]
	lea r9, [rdi+42976]
	lea rdx, [rdi+35584]
	lea r12, [rdi+42976]
	lea r13, [rdi+7296]
	lea r14, [rdi+4384]
	call s_pair
	lea r8, QWORD PTR [rdi+35584]
	lea r9, QWORD PTR [rdi+42976]
	lea rdx, QWORD PTR [rdi+4032]
	call p_vg_p521_mul_ifma
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
1228:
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
	jne 1228b
	lea r8, QWORD PTR [rdi+5536]
	call p_vg_p521_carry_r_ifma
	mov r10, rdi
	add r10, 2560
	call p_vg_p521_words_ifma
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
	call p_vg_p521_mul_mod_p_adx
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call p_vg_p521_mul_mod_p_adx
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call p_vg_p521_mul_mod_p_adx
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6

.globl s_zmulk
.p2align 6
s_zmulk:
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10]
	vpaddq zmm31, zmm11, zmm31
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+32]
	vpaddq zmm30, zmm19, zmm30
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+64]
	vpaddq zmm29, zmm16, zmm29
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+96]
	vpaddq zmm28, zmm13, zmm28
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+128]
	vpaddq zmm27, zmm21, zmm27
	vbroadcasti64x4 zmm26, YMMWORD PTR [r10+160]
	vpaddq zmm26, zmm18, zmm26
	vbroadcasti64x4 zmm25, YMMWORD PTR [r10+128]
	vpaddq zmm25, zmm15, zmm25
	vbroadcasti64x4 zmm24, YMMWORD PTR [r10+192]
	vpaddq zmm24, zmm12, zmm24
	vbroadcasti64x4 zmm23, YMMWORD PTR [r10+224]
	vpaddq zmm23, zmm20, zmm23
	vbroadcasti64x4 zmm22, YMMWORD PTR [r10+256]
	vpaddq zmm22, zmm17, zmm22
	vbroadcasti64x4 zmm21, YMMWORD PTR [r10+288]
	vpaddq zmm21, zmm14, zmm21
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+320]
	vbroadcasti64x4 zmm19, YMMWORD PTR [r10+320]
	vbroadcasti64x4 zmm18, YMMWORD PTR [r10+320]
	vbroadcasti64x4 zmm17, YMMWORD PTR [r10+352]
	vbroadcasti64x4 zmm16, YMMWORD PTR [r10+352]
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10+352]
	vpaddq zmm14, zmm3, zmm3
	vpaddq zmm13, zmm1, zmm1
	vpaddq zmm12, zmm14, zmm13
	vpsubq zmm11, zmm27, zmm21
	vpmadd52luq zmm20, zmm12, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+28672], zmm13
	vpxorq zmm13, zmm13, zmm13
	vpmadd52huq zmm13, zmm12, zmm11
	vpmadd52luq zmm19, zmm12, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+28736], zmm21
	vpxorq zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm12, zmm26
	vpaddq zmm12, zmm9, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+28800], zmm3
	vpsubq zmm3, zmm31, zmm28
	vpmadd52luq zmm15, zmm12, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+28864], zmm2
	vpxorq zmm2, zmm2, zmm2
	vpmadd52huq zmm2, zmm12, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+28928], zmm12
	vpaddq zmm12, zmm6, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+28992], zmm6
	vpaddq zmm6, zmm8, zmm12
	vmovdqu64 ZMMWORD PTR [rdi+29056], zmm25
	vpsubq zmm25, zmm28, zmm22
	vpmadd52luq zmm19, zmm6, zmm25
	vpmadd52huq zmm21, zmm6, zmm25
	vpmadd52luq zmm18, zmm6, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+29120], zmm28
	vpxorq zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm6, zmm11
	vpaddq zmm1, zmm1, zmm8
	vpmadd52luq zmm16, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+29184], zmm6
	vpxorq zmm6, zmm6, zmm6
	vpmadd52huq zmm6, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+29248], zmm22
	vpsubq zmm22, zmm30, zmm27
	vpmadd52luq zmm15, zmm1, zmm22
	vpmadd52huq zmm2, zmm1, zmm22
	vpaddq zmm9, zmm9, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+29312], zmm27
	vpaddq zmm27, zmm0, zmm9
	vpmadd52luq zmm20, zmm27, zmm25
	vpmadd52huq zmm13, zmm27, zmm25
	vpmadd52luq zmm19, zmm27, zmm11
	vpmadd52huq zmm21, zmm27, zmm11
	vpmadd52luq zmm18, zmm27, zmm26
	vpmadd52huq zmm28, zmm27, zmm26
	vpaddq zmm27, zmm4, zmm0
	vpmadd52luq zmm17, zmm27, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+29376], zmm1
	vpxorq zmm1, zmm1, zmm1
	vpmadd52huq zmm1, zmm27, zmm3
	vpmadd52luq zmm16, zmm27, zmm22
	vpmadd52huq zmm6, zmm27, zmm22
	vpsubq zmm3, zmm29, zmm26
	vpmadd52luq zmm15, zmm27, zmm3
	vpmadd52huq zmm2, zmm27, zmm3
	vpaddq zmm4, zmm4, zmm4
	vmovdqu64 ZMMWORD PTR [rdi+29440], zmm27
	vpaddq zmm27, zmm12, zmm4
	vpmadd52luq zmm20, zmm27, zmm26
	vpmadd52huq zmm13, zmm27, zmm26
	vpaddq zmm27, zmm7, zmm14
	vpmadd52luq zmm17, zmm27, zmm22
	vpmadd52huq zmm1, zmm27, zmm22
	vpmadd52luq zmm16, zmm27, zmm3
	vpmadd52huq zmm6, zmm27, zmm3
	vpaddq zmm22, zmm5, zmm14
	vpmadd52luq zmm18, zmm22, zmm25
	vpmadd52huq zmm28, zmm22, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+29504], zmm9
	vpaddq zmm9, zmm10, zmm12
	vpmadd52luq zmm17, zmm9, zmm3
	vpmadd52huq zmm1, zmm9, zmm3
	vpsubq zmm3, zmm29, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+29568], zmm29
	vpsubq zmm29, zmm3, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+29632], zmm26
	vmovdqa64 zmm26, zmm20
	vpmadd52luq zmm26, zmm12, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+29696], zmm9
	vmovdqa64 zmm9, zmm13
	vpmadd52huq zmm9, zmm12, zmm29
	vpsubq zmm12, zmm30, zmm24
	vpsubq zmm11, zmm12, zmm11
	vpmadd52luq zmm26, zmm14, zmm11
	vpmadd52huq zmm9, zmm14, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+29760], zmm30
	vmovdqa64 zmm30, zmm19
	vpmadd52luq zmm30, zmm14, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+29824], zmm27
	vmovdqa64 zmm27, zmm21
	vpmadd52huq zmm27, zmm14, zmm29
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+29056]
	vmovdqu64 ZMMWORD PTR [rdi+29888], zmm4
	vpsubq zmm4, zmm31, zmm14
	vpsubq zmm25, zmm4, zmm25
	vpmadd52luq zmm26, zmm0, zmm25
	vpmadd52huq zmm9, zmm0, zmm25
	vpmadd52luq zmm30, zmm0, zmm11
	vpmadd52huq zmm27, zmm0, zmm11
	vmovdqu64 ZMMWORD PTR [rdi+29952], zmm31
	vmovdqa64 zmm31, zmm18
	vpmadd52luq zmm31, zmm0, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+30016], zmm22
	vmovdqa64 zmm22, zmm28
	vpmadd52huq zmm22, zmm0, zmm29
	vpmadd52luq zmm30, zmm8, zmm25
	vpmadd52huq zmm27, zmm8, zmm25
	vpmadd52luq zmm31, zmm8, zmm11
	vpmadd52huq zmm22, zmm8, zmm11
	vpmadd52luq zmm31, zmm5, zmm25
	vpmadd52huq zmm22, zmm5, zmm25
	vpsubq zmm29, zmm17, zmm26
	vpsubq zmm25, zmm1, zmm9
	vpsubq zmm17, zmm16, zmm30
	vpsubq zmm16, zmm6, zmm27
	vpsubq zmm15, zmm15, zmm31
	vpsubq zmm11, zmm2, zmm22
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+28992]
	vmovdqu64 zmm2, ZMMWORD PTR [rdi+28864]
	vpaddq zmm6, zmm6, zmm2
	vpaddq zmm1, zmm6, zmm6
	vpmadd52luq zmm26, zmm1, zmm23
	vpmadd52huq zmm9, zmm1, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+28992], zmm25
	vpaddq zmm25, zmm2, zmm0
	vpmadd52luq zmm20, zmm25, zmm4
	vpmadd52huq zmm13, zmm25, zmm4
	vpmadd52luq zmm19, zmm25, zmm12
	vpmadd52huq zmm21, zmm25, zmm12
	vpmadd52luq zmm18, zmm25, zmm3
	vpmadd52huq zmm28, zmm25, zmm3
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+28800]
	vpaddq zmm25, zmm25, zmm10
	vmovdqu64 ZMMWORD PTR [rdi+28800], zmm29
	vpaddq zmm29, zmm25, zmm25
	vmovdqu64 ZMMWORD PTR [rdi+30080], zmm6
	vmovdqu64 zmm6, ZMMWORD PTR [rdi+28736]
	vmovdqu64 ZMMWORD PTR [rdi+30144], zmm16
	vpsubq zmm16, zmm24, zmm6
	vpmadd52luq zmm26, zmm29, zmm16
	vpmadd52huq zmm9, zmm29, zmm16
	vpmadd52luq zmm30, zmm29, zmm23
	vpmadd52huq zmm27, zmm29, zmm23
	vpaddq zmm10, zmm10, zmm8
	vpmadd52luq zmm19, zmm10, zmm4
	vpmadd52huq zmm21, zmm10, zmm4
	vpmadd52luq zmm18, zmm10, zmm12
	vpmadd52huq zmm28, zmm10, zmm12
	vpaddq zmm10, zmm7, zmm7
	vpaddq zmm10, zmm0, zmm10
	vmovdqu64 zmm0, ZMMWORD PTR [rdi+29248]
	vmovdqu64 ZMMWORD PTR [rdi+30208], zmm17
	vpsubq zmm17, zmm14, zmm0
	vpmadd52luq zmm26, zmm10, zmm17
	vpmadd52huq zmm9, zmm10, zmm17
	vpmadd52luq zmm30, zmm10, zmm16
	vpmadd52huq zmm27, zmm10, zmm16
	vpmadd52luq zmm31, zmm10, zmm23
	vpmadd52huq zmm22, zmm10, zmm23
	vmovdqu64 ZMMWORD PTR [rdi+30272], zmm25
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+30016]
	vpmadd52luq zmm20, zmm25, zmm12
	vpmadd52huq zmm13, zmm25, zmm12
	vpmadd52luq zmm19, zmm25, zmm3
	vpmadd52huq zmm21, zmm25, zmm3
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+29888]
	vpaddq zmm25, zmm8, zmm25
	vpmadd52luq zmm30, zmm25, zmm17
	vpmadd52huq zmm27, zmm25, zmm17
	vpmadd52luq zmm31, zmm25, zmm16
	vpmadd52huq zmm22, zmm25, zmm16
	vpaddq zmm16, zmm7, zmm5
	vpmadd52luq zmm18, zmm16, zmm4
	vpmadd52huq zmm28, zmm16, zmm4
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+28672]
	vpaddq zmm16, zmm5, zmm16
	vpmadd52luq zmm31, zmm16, zmm17
	vpmadd52huq zmm22, zmm16, zmm17
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+29184]
	vpmadd52luq zmm20, zmm17, zmm3
	vpmadd52huq zmm13, zmm17, zmm3
	vbroadcasti64x4 zmm17, YMMWORD PTR [r10+384]
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+384]
	vpsubq zmm18, zmm18, zmm31
	vpsubq zmm28, zmm28, zmm22
	vbroadcasti64x4 zmm8, YMMWORD PTR [r10+416]
	vpaddq zmm8, zmm18, zmm8
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+29824]
	vpaddq zmm7, zmm18, zmm16
	vpmadd52luq zmm8, zmm7, zmm14
	vpmadd52huq zmm28, zmm7, zmm14
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+29696]
	vpaddq zmm4, zmm5, zmm25
	vpmadd52luq zmm8, zmm4, zmm24
	vpmadd52huq zmm28, zmm4, zmm24
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+29504]
	vpaddq zmm3, zmm2, zmm3
	vpaddq zmm2, zmm3, zmm10
	vpmadd52luq zmm8, zmm2, zmm23
	vpmadd52huq zmm28, zmm2, zmm23
	vpaddq zmm25, zmm25, zmm1
	vmovdqa64 zmm1, zmm30
	vpmadd52luq zmm1, zmm25, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+29504], zmm8
	vmovdqa64 zmm8, zmm27
	vpmadd52huq zmm8, zmm25, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+28864], zmm28
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+28928]
	vmovdqu64 ZMMWORD PTR [rdi+29184], zmm22
	vpaddq zmm22, zmm28, zmm28
	vpaddq zmm22, zmm10, zmm22
	vpmadd52luq zmm1, zmm22, zmm6
	vpmadd52huq zmm8, zmm22, zmm6
	vpaddq zmm28, zmm28, zmm18
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+29120]
	vpmadd52luq zmm15, zmm28, zmm18
	vpmadd52huq zmm11, zmm28, zmm18
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+29376]
	vpaddq zmm5, zmm10, zmm5
	vmovdqu64 ZMMWORD PTR [rdi+29696], zmm8
	vmovdqu64 zmm8, ZMMWORD PTR [rdi+29312]
	vpmadd52luq zmm15, zmm5, zmm8
	vpmadd52huq zmm11, zmm5, zmm8
	vmovdqu64 ZMMWORD PTR [rdi+29824], zmm1
	vmovdqu64 zmm1, ZMMWORD PTR [rdi+29440]
	vpaddq zmm3, zmm1, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+28928], zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+29632]
	vpmadd52luq zmm15, zmm3, zmm31
	vpmadd52huq zmm11, zmm3, zmm31
	vpsubq zmm30, zmm19, zmm30
	vpsubq zmm27, zmm21, zmm27
	vmovdqu64 ZMMWORD PTR [rdi+28672], zmm15
	vbroadcasti64x4 zmm15, YMMWORD PTR [r10+416]
	vpaddq zmm15, zmm30, zmm15
	vpmadd52luq zmm15, zmm4, zmm14
	vpmadd52huq zmm27, zmm4, zmm14
	vpmadd52luq zmm15, zmm2, zmm24
	vpmadd52huq zmm27, zmm2, zmm24
	vpaddq zmm30, zmm16, zmm29
	vpmadd52luq zmm15, zmm30, zmm23
	vpmadd52huq zmm27, zmm30, zmm23
	vmovdqa64 zmm29, zmm26
	vpmadd52luq zmm29, zmm22, zmm0
	vmovdqa64 zmm16, zmm9
	vpmadd52huq zmm16, zmm22, zmm0
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+30272]
	vpaddq zmm22, zmm22, zmm10
	vpaddq zmm10, zmm22, zmm22
	vpmadd52luq zmm29, zmm10, zmm6
	vpmadd52huq zmm16, zmm10, zmm6
	vpsubq zmm19, zmm12, zmm19
	vpxorq zmm12, zmm12, zmm12
	vpsubq zmm21, zmm12, zmm21
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+30208]
	vpsubq zmm19, zmm19, zmm12
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+30144]
	vpsubq zmm21, zmm21, zmm10
	vpmadd52luq zmm12, zmm5, zmm18
	vpmadd52huq zmm10, zmm5, zmm18
	vpmadd52luq zmm12, zmm3, zmm8
	vpmadd52huq zmm10, zmm3, zmm8
	vpmadd52luq zmm12, zmm7, zmm31
	vpmadd52huq zmm10, zmm7, zmm31
	vpsubq zmm26, zmm20, zmm26
	vpsubq zmm9, zmm13, zmm9
	vmovdqu64 ZMMWORD PTR [rdi+30144], zmm12
	vbroadcasti64x4 zmm12, YMMWORD PTR [r10+320]
	vpaddq zmm12, zmm26, zmm12
	vpmadd52luq zmm12, zmm2, zmm14
	vpmadd52huq zmm9, zmm2, zmm14
	vpmadd52luq zmm12, zmm30, zmm24
	vpmadd52huq zmm9, zmm30, zmm24
	vpmadd52luq zmm12, zmm25, zmm23
	vpmadd52huq zmm9, zmm25, zmm23
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+29952]
	vpmadd52luq zmm19, zmm22, zmm26
	vpmadd52huq zmm21, zmm22, zmm26
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+30080]
	vpaddq zmm24, zmm24, zmm1
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+29760]
	vpmadd52luq zmm19, zmm24, zmm23
	vpmadd52huq zmm21, zmm24, zmm23
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+29568]
	vpmadd52luq zmm19, zmm28, zmm22
	vpmadd52huq zmm21, zmm28, zmm22
	vpsubq zmm20, zmm17, zmm20
	vpxorq zmm17, zmm17, zmm17
	vpsubq zmm17, zmm17, zmm13
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+28800]
	vpsubq zmm20, zmm20, zmm14
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+28992]
	vpsubq zmm17, zmm17, zmm13
	vpmadd52luq zmm14, zmm3, zmm18
	vpmadd52huq zmm13, zmm3, zmm18
	vpmadd52luq zmm14, zmm7, zmm8
	vpmadd52huq zmm13, zmm7, zmm8
	vpmadd52luq zmm14, zmm4, zmm31
	vpmadd52huq zmm13, zmm4, zmm31
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+28928]
	vpmadd52luq zmm31, zmm30, zmm0
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+29184]
	vpmadd52huq zmm18, zmm30, zmm0
	vpmadd52luq zmm31, zmm25, zmm6
	vpmadd52huq zmm18, zmm25, zmm6
	vpmadd52luq zmm20, zmm24, zmm26
	vpmadd52huq zmm17, zmm24, zmm26
	vpmadd52luq zmm20, zmm28, zmm23
	vpmadd52huq zmm17, zmm28, zmm23
	vpmadd52luq zmm20, zmm5, zmm22
	vpmadd52huq zmm17, zmm5, zmm22
	vpsllq zmm30, zmm27, 5
	vpaddq zmm30, zmm29, zmm30
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+28864]
	vpsllq zmm29, zmm29, 5
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+29824]
	vpaddq zmm29, zmm28, zmm29
	vpsllq zmm28, zmm13, 5
	vpaddq zmm31, zmm31, zmm28
	vpsllq zmm28, zmm10, 5
	vpaddq zmm28, zmm12, zmm28
	vpsllq zmm27, zmm11, 5
	vpaddq zmm27, zmm15, zmm27
	vpsllq zmm26, zmm17, 5
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+29504]
	vpaddq zmm26, zmm25, zmm26
	vpsllq zmm25, zmm21, 5
	vpaddq zmm25, zmm14, zmm25
	vpsllq zmm24, zmm16, 4
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+30144]
	vpaddq zmm24, zmm23, zmm24
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+29696]
	vpsllq zmm23, zmm23, 4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+28672]
	vpaddq zmm23, zmm22, zmm23
	vpsllq zmm22, zmm18, 4
	vpaddq zmm22, zmm20, zmm22
	vpsllq zmm21, zmm9, 4
	vpaddq zmm21, zmm19, zmm21
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm30, zmm20
	vpsrlq zmm19, zmm27, 47
	vpaddq zmm0, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm29, zmm20
	vpsrlq zmm19, zmm26, 47
	vpaddq zmm8, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm31, zmm20
	vpsrlq zmm19, zmm25, 47
	vpaddq zmm5, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+448]
	vpandq zmm20, zmm28, zmm20
	vpsrlq zmm19, zmm24, 47
	vpaddq zmm2, zmm20, zmm19
	vbroadcasti64x4 zmm20, YMMWORD PTR [r10+160]
	vpandq zmm20, zmm27, zmm20
	vpsrlq zmm27, zmm23, 47
	vpaddq zmm10, zmm20, zmm27
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpandq zmm27, zmm26, zmm27
	vpsrlq zmm26, zmm22, 47
	vpaddq zmm7, zmm27, zmm26
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpandq zmm27, zmm25, zmm27
	vpsrlq zmm26, zmm21, 47
	vpaddq zmm4, zmm27, zmm26
	vbroadcasti64x4 zmm27, YMMWORD PTR [r10+160]
	vpandq zmm27, zmm24, zmm27
	vpsrlq zmm30, zmm30, 48
	vpaddq zmm1, zmm27, zmm30
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+160]
	vpandq zmm30, zmm23, zmm30
	vpsrlq zmm29, zmm29, 48
	vpaddq zmm9, zmm30, zmm29
	vbroadcasti64x4 zmm30, YMMWORD PTR [r10+160]
	vpandq zmm30, zmm22, zmm30
	vpsrlq zmm31, zmm31, 48
	vpaddq zmm6, zmm30, zmm31
	vbroadcasti64x4 zmm31, YMMWORD PTR [r10+160]
	vpandq zmm31, zmm21, zmm31
	vpsrlq zmm30, zmm28, 48
	vpaddq zmm3, zmm31, zmm30
	ret
.globl s_pair
.p2align 6
s_pair:
	vmovdqu64 ymm0, [r8+0]
	vinserti64x4 zmm0, zmm0, [r12+0], 1
	vmovdqu64 ymm1, [r8+32]
	vinserti64x4 zmm1, zmm1, [r12+32], 1
	vmovdqu64 ymm2, [r8+64]
	vinserti64x4 zmm2, zmm2, [r12+64], 1
	vmovdqu64 ymm3, [r8+96]
	vinserti64x4 zmm3, zmm3, [r12+96], 1
	vmovdqu64 ymm4, [r8+128]
	vinserti64x4 zmm4, zmm4, [r12+128], 1
	vmovdqu64 ymm5, [r8+160]
	vinserti64x4 zmm5, zmm5, [r12+160], 1
	vmovdqu64 ymm6, [r8+192]
	vinserti64x4 zmm6, zmm6, [r12+192], 1
	vmovdqu64 ymm7, [r8+224]
	vinserti64x4 zmm7, zmm7, [r12+224], 1
	vmovdqu64 ymm8, [r8+256]
	vinserti64x4 zmm8, zmm8, [r12+256], 1
	vmovdqu64 ymm9, [r8+288]
	vinserti64x4 zmm9, zmm9, [r12+288], 1
	vmovdqu64 ymm10, [r8+320]
	vinserti64x4 zmm10, zmm10, [r12+320], 1
	vmovdqu64 ymm11, [r9+0]
	vinserti64x4 zmm11, zmm11, [r13+0], 1
	vmovdqu64 ymm12, [r9+32]
	vinserti64x4 zmm12, zmm12, [r13+32], 1
	vmovdqu64 ymm13, [r9+64]
	vinserti64x4 zmm13, zmm13, [r13+64], 1
	vmovdqu64 ymm14, [r9+96]
	vinserti64x4 zmm14, zmm14, [r13+96], 1
	vmovdqu64 ymm15, [r9+128]
	vinserti64x4 zmm15, zmm15, [r13+128], 1
	vmovdqu64 ymm16, [r9+160]
	vinserti64x4 zmm16, zmm16, [r13+160], 1
	vmovdqu64 ymm17, [r9+192]
	vinserti64x4 zmm17, zmm17, [r13+192], 1
	vmovdqu64 ymm18, [r9+224]
	vinserti64x4 zmm18, zmm18, [r13+224], 1
	vmovdqu64 ymm19, [r9+256]
	vinserti64x4 zmm19, zmm19, [r13+256], 1
	vmovdqu64 ymm20, [r9+288]
	vinserti64x4 zmm20, zmm20, [r13+288], 1
	vmovdqu64 ymm21, [r9+320]
	vinserti64x4 zmm21, zmm21, [r13+320], 1
	call s_zmulk
	vmovdqu64 [rdx+0], ymm0
	vextracti64x4 [r14+0], zmm0, 1
	vmovdqu64 [rdx+32], ymm1
	vextracti64x4 [r14+32], zmm1, 1
	vmovdqu64 [rdx+64], ymm2
	vextracti64x4 [r14+64], zmm2, 1
	vmovdqu64 [rdx+96], ymm3
	vextracti64x4 [r14+96], zmm3, 1
	vmovdqu64 [rdx+128], ymm4
	vextracti64x4 [r14+128], zmm4, 1
	vmovdqu64 [rdx+160], ymm5
	vextracti64x4 [r14+160], zmm5, 1
	vmovdqu64 [rdx+192], ymm6
	vextracti64x4 [r14+192], zmm6, 1
	vmovdqu64 [rdx+224], ymm7
	vextracti64x4 [r14+224], zmm7, 1
	vmovdqu64 [rdx+256], ymm8
	vextracti64x4 [r14+256], zmm8, 1
	vmovdqu64 [rdx+288], ymm9
	vextracti64x4 [r14+288], zmm9, 1
	vmovdqu64 [rdx+320], ymm10
	vextracti64x4 [r14+320], zmm10, 1
	ret
.globl s_pair_ca
.p2align 6
s_pair_ca:
	vmovdqu64 ymm0, [r8+0]
	vinserti64x4 zmm0, zmm0, [r12+0], 1
	vmovdqu64 ymm1, [r8+32]
	vinserti64x4 zmm1, zmm1, [r12+32], 1
	vmovdqu64 ymm2, [r8+64]
	vinserti64x4 zmm2, zmm2, [r12+64], 1
	vmovdqu64 ymm3, [r8+96]
	vinserti64x4 zmm3, zmm3, [r12+96], 1
	vmovdqu64 ymm4, [r8+128]
	vinserti64x4 zmm4, zmm4, [r12+128], 1
	vmovdqu64 ymm5, [r8+160]
	vinserti64x4 zmm5, zmm5, [r12+160], 1
	vmovdqu64 ymm6, [r8+192]
	vinserti64x4 zmm6, zmm6, [r12+192], 1
	vmovdqu64 ymm7, [r8+224]
	vinserti64x4 zmm7, zmm7, [r12+224], 1
	vmovdqu64 ymm8, [r8+256]
	vinserti64x4 zmm8, zmm8, [r12+256], 1
	vmovdqu64 ymm9, [r8+288]
	vinserti64x4 zmm9, zmm9, [r12+288], 1
	vmovdqu64 ymm10, [r8+320]
	vinserti64x4 zmm10, zmm10, [r12+320], 1
	vmovdqu64 ymm11, [r9+0]
	vinserti64x4 zmm11, zmm11, [r13+0], 1
	vmovdqu64 ymm12, [r9+32]
	vinserti64x4 zmm12, zmm12, [r13+32], 1
	vmovdqu64 ymm13, [r9+64]
	vinserti64x4 zmm13, zmm13, [r13+64], 1
	vmovdqu64 ymm14, [r9+96]
	vinserti64x4 zmm14, zmm14, [r13+96], 1
	vmovdqu64 ymm15, [r9+128]
	vinserti64x4 zmm15, zmm15, [r13+128], 1
	vmovdqu64 ymm16, [r9+160]
	vinserti64x4 zmm16, zmm16, [r13+160], 1
	vmovdqu64 ymm17, [r9+192]
	vinserti64x4 zmm17, zmm17, [r13+192], 1
	vmovdqu64 ymm18, [r9+224]
	vinserti64x4 zmm18, zmm18, [r13+224], 1
	vmovdqu64 ymm19, [r9+256]
	vinserti64x4 zmm19, zmm19, [r13+256], 1
	vmovdqu64 ymm20, [r9+288]
	vinserti64x4 zmm20, zmm20, [r13+288], 1
	vmovdqu64 ymm21, [r9+320]
	vinserti64x4 zmm21, zmm21, [r13+320], 1
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+448]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vpsrlq zmm30, zmm0, 48
	vpandq zmm0, zmm0, zmm28
	vpsrlq zmm31, zmm1, 47
	vpandq zmm1, zmm1, zmm29
	vpaddq zmm1, zmm1, zmm30
	vpsrlq zmm30, zmm2, 48
	vpandq zmm2, zmm2, zmm28
	vpaddq zmm2, zmm2, zmm31
	vpsrlq zmm31, zmm3, 47
	vpandq zmm3, zmm3, zmm29
	vpaddq zmm3, zmm3, zmm30
	vpsrlq zmm30, zmm4, 47
	vpandq zmm4, zmm4, zmm29
	vpaddq zmm4, zmm4, zmm31
	vpsrlq zmm31, zmm5, 48
	vpandq zmm5, zmm5, zmm28
	vpaddq zmm5, zmm5, zmm30
	vpsrlq zmm30, zmm6, 47
	vpandq zmm6, zmm6, zmm29
	vpaddq zmm6, zmm6, zmm31
	vpsrlq zmm31, zmm7, 47
	vpandq zmm7, zmm7, zmm29
	vpaddq zmm7, zmm7, zmm30
	vpsrlq zmm30, zmm8, 48
	vpandq zmm8, zmm8, zmm28
	vpaddq zmm8, zmm8, zmm31
	vpsrlq zmm31, zmm9, 47
	vpandq zmm9, zmm9, zmm29
	vpaddq zmm9, zmm9, zmm30
	vpsrlq zmm30, zmm10, 47
	vpandq zmm10, zmm10, zmm29
	vpaddq zmm10, zmm10, zmm31
	vpaddq zmm0, zmm0, zmm30
	call s_zmulk
	vmovdqu64 [rdx+0], ymm0
	vextracti64x4 [r14+0], zmm0, 1
	vmovdqu64 [rdx+32], ymm1
	vextracti64x4 [r14+32], zmm1, 1
	vmovdqu64 [rdx+64], ymm2
	vextracti64x4 [r14+64], zmm2, 1
	vmovdqu64 [rdx+96], ymm3
	vextracti64x4 [r14+96], zmm3, 1
	vmovdqu64 [rdx+128], ymm4
	vextracti64x4 [r14+128], zmm4, 1
	vmovdqu64 [rdx+160], ymm5
	vextracti64x4 [r14+160], zmm5, 1
	vmovdqu64 [rdx+192], ymm6
	vextracti64x4 [r14+192], zmm6, 1
	vmovdqu64 [rdx+224], ymm7
	vextracti64x4 [r14+224], zmm7, 1
	vmovdqu64 [rdx+256], ymm8
	vextracti64x4 [r14+256], zmm8, 1
	vmovdqu64 [rdx+288], ymm9
	vextracti64x4 [r14+288], zmm9, 1
	vmovdqu64 [rdx+320], ymm10
	vextracti64x4 [r14+320], zmm10, 1
	ret
.globl s_pair_ca_cb
.p2align 6
s_pair_ca_cb:
	vmovdqu64 ymm0, [r8+0]
	vinserti64x4 zmm0, zmm0, [r12+0], 1
	vmovdqu64 ymm1, [r8+32]
	vinserti64x4 zmm1, zmm1, [r12+32], 1
	vmovdqu64 ymm2, [r8+64]
	vinserti64x4 zmm2, zmm2, [r12+64], 1
	vmovdqu64 ymm3, [r8+96]
	vinserti64x4 zmm3, zmm3, [r12+96], 1
	vmovdqu64 ymm4, [r8+128]
	vinserti64x4 zmm4, zmm4, [r12+128], 1
	vmovdqu64 ymm5, [r8+160]
	vinserti64x4 zmm5, zmm5, [r12+160], 1
	vmovdqu64 ymm6, [r8+192]
	vinserti64x4 zmm6, zmm6, [r12+192], 1
	vmovdqu64 ymm7, [r8+224]
	vinserti64x4 zmm7, zmm7, [r12+224], 1
	vmovdqu64 ymm8, [r8+256]
	vinserti64x4 zmm8, zmm8, [r12+256], 1
	vmovdqu64 ymm9, [r8+288]
	vinserti64x4 zmm9, zmm9, [r12+288], 1
	vmovdqu64 ymm10, [r8+320]
	vinserti64x4 zmm10, zmm10, [r12+320], 1
	vmovdqu64 ymm11, [r9+0]
	vinserti64x4 zmm11, zmm11, [r13+0], 1
	vmovdqu64 ymm12, [r9+32]
	vinserti64x4 zmm12, zmm12, [r13+32], 1
	vmovdqu64 ymm13, [r9+64]
	vinserti64x4 zmm13, zmm13, [r13+64], 1
	vmovdqu64 ymm14, [r9+96]
	vinserti64x4 zmm14, zmm14, [r13+96], 1
	vmovdqu64 ymm15, [r9+128]
	vinserti64x4 zmm15, zmm15, [r13+128], 1
	vmovdqu64 ymm16, [r9+160]
	vinserti64x4 zmm16, zmm16, [r13+160], 1
	vmovdqu64 ymm17, [r9+192]
	vinserti64x4 zmm17, zmm17, [r13+192], 1
	vmovdqu64 ymm18, [r9+224]
	vinserti64x4 zmm18, zmm18, [r13+224], 1
	vmovdqu64 ymm19, [r9+256]
	vinserti64x4 zmm19, zmm19, [r13+256], 1
	vmovdqu64 ymm20, [r9+288]
	vinserti64x4 zmm20, zmm20, [r13+288], 1
	vmovdqu64 ymm21, [r9+320]
	vinserti64x4 zmm21, zmm21, [r13+320], 1
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+448]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vpsrlq zmm30, zmm0, 48
	vpandq zmm0, zmm0, zmm28
	vpsrlq zmm31, zmm1, 47
	vpandq zmm1, zmm1, zmm29
	vpaddq zmm1, zmm1, zmm30
	vpsrlq zmm30, zmm2, 48
	vpandq zmm2, zmm2, zmm28
	vpaddq zmm2, zmm2, zmm31
	vpsrlq zmm31, zmm3, 47
	vpandq zmm3, zmm3, zmm29
	vpaddq zmm3, zmm3, zmm30
	vpsrlq zmm30, zmm4, 47
	vpandq zmm4, zmm4, zmm29
	vpaddq zmm4, zmm4, zmm31
	vpsrlq zmm31, zmm5, 48
	vpandq zmm5, zmm5, zmm28
	vpaddq zmm5, zmm5, zmm30
	vpsrlq zmm30, zmm6, 47
	vpandq zmm6, zmm6, zmm29
	vpaddq zmm6, zmm6, zmm31
	vpsrlq zmm31, zmm7, 47
	vpandq zmm7, zmm7, zmm29
	vpaddq zmm7, zmm7, zmm30
	vpsrlq zmm30, zmm8, 48
	vpandq zmm8, zmm8, zmm28
	vpaddq zmm8, zmm8, zmm31
	vpsrlq zmm31, zmm9, 47
	vpandq zmm9, zmm9, zmm29
	vpaddq zmm9, zmm9, zmm30
	vpsrlq zmm30, zmm10, 47
	vpandq zmm10, zmm10, zmm29
	vpaddq zmm10, zmm10, zmm31
	vpaddq zmm0, zmm0, zmm30
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+448]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vpsrlq zmm30, zmm11, 48
	vpandq zmm11, zmm11, zmm28
	vpsrlq zmm31, zmm12, 47
	vpandq zmm12, zmm12, zmm29
	vpaddq zmm12, zmm12, zmm30
	vpsrlq zmm30, zmm13, 48
	vpandq zmm13, zmm13, zmm28
	vpaddq zmm13, zmm13, zmm31
	vpsrlq zmm31, zmm14, 47
	vpandq zmm14, zmm14, zmm29
	vpaddq zmm14, zmm14, zmm30
	vpsrlq zmm30, zmm15, 47
	vpandq zmm15, zmm15, zmm29
	vpaddq zmm15, zmm15, zmm31
	vpsrlq zmm31, zmm16, 48
	vpandq zmm16, zmm16, zmm28
	vpaddq zmm16, zmm16, zmm30
	vpsrlq zmm30, zmm17, 47
	vpandq zmm17, zmm17, zmm29
	vpaddq zmm17, zmm17, zmm31
	vpsrlq zmm31, zmm18, 47
	vpandq zmm18, zmm18, zmm29
	vpaddq zmm18, zmm18, zmm30
	vpsrlq zmm30, zmm19, 48
	vpandq zmm19, zmm19, zmm28
	vpaddq zmm19, zmm19, zmm31
	vpsrlq zmm31, zmm20, 47
	vpandq zmm20, zmm20, zmm29
	vpaddq zmm20, zmm20, zmm30
	vpsrlq zmm30, zmm21, 47
	vpandq zmm21, zmm21, zmm29
	vpaddq zmm21, zmm21, zmm31
	vpaddq zmm11, zmm11, zmm30
	call s_zmulk
	vmovdqu64 [rdx+0], ymm0
	vextracti64x4 [r14+0], zmm0, 1
	vmovdqu64 [rdx+32], ymm1
	vextracti64x4 [r14+32], zmm1, 1
	vmovdqu64 [rdx+64], ymm2
	vextracti64x4 [r14+64], zmm2, 1
	vmovdqu64 [rdx+96], ymm3
	vextracti64x4 [r14+96], zmm3, 1
	vmovdqu64 [rdx+128], ymm4
	vextracti64x4 [r14+128], zmm4, 1
	vmovdqu64 [rdx+160], ymm5
	vextracti64x4 [r14+160], zmm5, 1
	vmovdqu64 [rdx+192], ymm6
	vextracti64x4 [r14+192], zmm6, 1
	vmovdqu64 [rdx+224], ymm7
	vextracti64x4 [r14+224], zmm7, 1
	vmovdqu64 [rdx+256], ymm8
	vextracti64x4 [r14+256], zmm8, 1
	vmovdqu64 [rdx+288], ymm9
	vextracti64x4 [r14+288], zmm9, 1
	vmovdqu64 [rdx+320], ymm10
	vextracti64x4 [r14+320], zmm10, 1
	ret
.globl s_pair_cb
.p2align 6
s_pair_cb:
	vmovdqu64 ymm0, [r8+0]
	vinserti64x4 zmm0, zmm0, [r12+0], 1
	vmovdqu64 ymm1, [r8+32]
	vinserti64x4 zmm1, zmm1, [r12+32], 1
	vmovdqu64 ymm2, [r8+64]
	vinserti64x4 zmm2, zmm2, [r12+64], 1
	vmovdqu64 ymm3, [r8+96]
	vinserti64x4 zmm3, zmm3, [r12+96], 1
	vmovdqu64 ymm4, [r8+128]
	vinserti64x4 zmm4, zmm4, [r12+128], 1
	vmovdqu64 ymm5, [r8+160]
	vinserti64x4 zmm5, zmm5, [r12+160], 1
	vmovdqu64 ymm6, [r8+192]
	vinserti64x4 zmm6, zmm6, [r12+192], 1
	vmovdqu64 ymm7, [r8+224]
	vinserti64x4 zmm7, zmm7, [r12+224], 1
	vmovdqu64 ymm8, [r8+256]
	vinserti64x4 zmm8, zmm8, [r12+256], 1
	vmovdqu64 ymm9, [r8+288]
	vinserti64x4 zmm9, zmm9, [r12+288], 1
	vmovdqu64 ymm10, [r8+320]
	vinserti64x4 zmm10, zmm10, [r12+320], 1
	vmovdqu64 ymm11, [r9+0]
	vinserti64x4 zmm11, zmm11, [r13+0], 1
	vmovdqu64 ymm12, [r9+32]
	vinserti64x4 zmm12, zmm12, [r13+32], 1
	vmovdqu64 ymm13, [r9+64]
	vinserti64x4 zmm13, zmm13, [r13+64], 1
	vmovdqu64 ymm14, [r9+96]
	vinserti64x4 zmm14, zmm14, [r13+96], 1
	vmovdqu64 ymm15, [r9+128]
	vinserti64x4 zmm15, zmm15, [r13+128], 1
	vmovdqu64 ymm16, [r9+160]
	vinserti64x4 zmm16, zmm16, [r13+160], 1
	vmovdqu64 ymm17, [r9+192]
	vinserti64x4 zmm17, zmm17, [r13+192], 1
	vmovdqu64 ymm18, [r9+224]
	vinserti64x4 zmm18, zmm18, [r13+224], 1
	vmovdqu64 ymm19, [r9+256]
	vinserti64x4 zmm19, zmm19, [r13+256], 1
	vmovdqu64 ymm20, [r9+288]
	vinserti64x4 zmm20, zmm20, [r13+288], 1
	vmovdqu64 ymm21, [r9+320]
	vinserti64x4 zmm21, zmm21, [r13+320], 1
	vbroadcasti64x4 zmm28, YMMWORD PTR [r10+448]
	vbroadcasti64x4 zmm29, YMMWORD PTR [r10+160]
	vpsrlq zmm30, zmm11, 48
	vpandq zmm11, zmm11, zmm28
	vpsrlq zmm31, zmm12, 47
	vpandq zmm12, zmm12, zmm29
	vpaddq zmm12, zmm12, zmm30
	vpsrlq zmm30, zmm13, 48
	vpandq zmm13, zmm13, zmm28
	vpaddq zmm13, zmm13, zmm31
	vpsrlq zmm31, zmm14, 47
	vpandq zmm14, zmm14, zmm29
	vpaddq zmm14, zmm14, zmm30
	vpsrlq zmm30, zmm15, 47
	vpandq zmm15, zmm15, zmm29
	vpaddq zmm15, zmm15, zmm31
	vpsrlq zmm31, zmm16, 48
	vpandq zmm16, zmm16, zmm28
	vpaddq zmm16, zmm16, zmm30
	vpsrlq zmm30, zmm17, 47
	vpandq zmm17, zmm17, zmm29
	vpaddq zmm17, zmm17, zmm31
	vpsrlq zmm31, zmm18, 47
	vpandq zmm18, zmm18, zmm29
	vpaddq zmm18, zmm18, zmm30
	vpsrlq zmm30, zmm19, 48
	vpandq zmm19, zmm19, zmm28
	vpaddq zmm19, zmm19, zmm31
	vpsrlq zmm31, zmm20, 47
	vpandq zmm20, zmm20, zmm29
	vpaddq zmm20, zmm20, zmm30
	vpsrlq zmm30, zmm21, 47
	vpandq zmm21, zmm21, zmm29
	vpaddq zmm21, zmm21, zmm31
	vpaddq zmm11, zmm11, zmm30
	call s_zmulk
	vmovdqu64 [rdx+0], ymm0
	vextracti64x4 [r14+0], zmm0, 1
	vmovdqu64 [rdx+32], ymm1
	vextracti64x4 [r14+32], zmm1, 1
	vmovdqu64 [rdx+64], ymm2
	vextracti64x4 [r14+64], zmm2, 1
	vmovdqu64 [rdx+96], ymm3
	vextracti64x4 [r14+96], zmm3, 1
	vmovdqu64 [rdx+128], ymm4
	vextracti64x4 [r14+128], zmm4, 1
	vmovdqu64 [rdx+160], ymm5
	vextracti64x4 [r14+160], zmm5, 1
	vmovdqu64 [rdx+192], ymm6
	vextracti64x4 [r14+192], zmm6, 1
	vmovdqu64 [rdx+224], ymm7
	vextracti64x4 [r14+224], zmm7, 1
	vmovdqu64 [rdx+256], ymm8
	vextracti64x4 [r14+256], zmm8, 1
	vmovdqu64 [rdx+288], ymm9
	vextracti64x4 [r14+288], zmm9, 1
	vmovdqu64 [rdx+320], ymm10
	vextracti64x4 [r14+320], zmm10, 1
	ret
.section .note.GNU-stack,"",@progbits
