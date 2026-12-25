#ifdef __APPLE__
#define SYM(n) _##n
#else
#define SYM(n) n
#endif

.text
.p2align 6
.globl SYM(vg_inv4)
SYM(vg_inv4):
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #2560]
	movz x11, #1
	movz x12, #0
	movz x1, #1
	movz x19, #10
	ldr x2, [x0, #2568]
	str x2, [x0, #2272]
	ldr x2, [x0, #2576]
	str x2, [x0, #2280]
	ldr x2, [x0, #2584]
	str x2, [x0, #2288]
	ldr x2, [x0, #2592]
	str x2, [x0, #2296]
	str x12, [x0, #2304]
	ldr x2, [x0, #2600]
	str x2, [x0, #2312]
	ldr x2, [x0, #2608]
	str x2, [x0, #2320]
	ldr x2, [x0, #2616]
	str x2, [x0, #2328]
	ldr x2, [x0, #2624]
	str x2, [x0, #2336]
	str x12, [x0, #2344]
	str x12, [x0, #2352]
	str x12, [x0, #2360]
	str x12, [x0, #2368]
	str x12, [x0, #2376]
	str x12, [x0, #2384]
	ldr x2, [x0, #2632]
	str x2, [x0, #2392]
	ldr x2, [x0, #2640]
	str x2, [x0, #2400]
	ldr x2, [x0, #2648]
	str x2, [x0, #2408]
	ldr x2, [x0, #2656]
	str x2, [x0, #2416]
	str x12, [x0, #2424]
20:
	sub x19, x19, #1
	movz x11, #1
	movz x12, #0
	ldr x2, [x0, #2272]
	ldr x3, [x0, #2312]
	movz x4, #1
	movz x5, #0
	movz x6, #0
	movz x7, #1
	mov v31.d[0], x30
	bl SYM(vg_divsteps59)
	umov x30, v31.d[0]
	movz x12, #0
	add x2, x0, #2272
	add x3, x0, #2312
	add x8, x0, #2512
	movz x9, #5
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	ldr x2, [x0, #2512]
	ldr x3, [x0, #2520]
	extr x8, x3, x2, #59
	str x8, [x0, #2432]
	ldr x2, [x0, #2520]
	ldr x3, [x0, #2528]
	extr x8, x3, x2, #59
	str x8, [x0, #2440]
	ldr x2, [x0, #2528]
	ldr x3, [x0, #2536]
	extr x8, x3, x2, #59
	str x8, [x0, #2448]
	ldr x2, [x0, #2536]
	ldr x3, [x0, #2544]
	extr x8, x3, x2, #59
	str x8, [x0, #2456]
	ldr x3, [x0, #2544]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #2464]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #2272
	add x3, x0, #2312
	add x8, x0, #2512
	movz x9, #5
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #2512]
	ldr x3, [x0, #2520]
	extr x8, x3, x2, #59
	str x8, [x0, #2472]
	ldr x2, [x0, #2520]
	ldr x3, [x0, #2528]
	extr x8, x3, x2, #59
	str x8, [x0, #2480]
	ldr x2, [x0, #2528]
	ldr x3, [x0, #2536]
	extr x8, x3, x2, #59
	str x8, [x0, #2488]
	ldr x2, [x0, #2536]
	ldr x3, [x0, #2544]
	extr x8, x3, x2, #59
	str x8, [x0, #2496]
	ldr x3, [x0, #2544]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #2504]
	ldr x2, [x0, #2432]
	str x2, [x0, #2272]
	ldr x2, [x0, #2440]
	str x2, [x0, #2280]
	ldr x2, [x0, #2448]
	str x2, [x0, #2288]
	ldr x2, [x0, #2456]
	str x2, [x0, #2296]
	ldr x2, [x0, #2464]
	str x2, [x0, #2304]
	ldr x2, [x0, #2472]
	str x2, [x0, #2312]
	ldr x2, [x0, #2480]
	str x2, [x0, #2320]
	ldr x2, [x0, #2488]
	str x2, [x0, #2328]
	ldr x2, [x0, #2496]
	str x2, [x0, #2336]
	ldr x2, [x0, #2504]
	str x2, [x0, #2344]
	add x2, x0, #2352
	add x3, x0, #2392
	add x8, x0, #2512
	movz x9, #5
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	ldr x2, [x0, #2512]
	ldr x17, [x0, #2664]
	mul x16, x2, x17
	ldr x3, [x0, #2544]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #2552]
	movz x10, #0
	ldr x2, [x0, #2568]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2512]
	ldr x2, [x0, #2576]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2520]
	ldr x2, [x0, #2584]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2528]
	ldr x2, [x0, #2592]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2536]
	ldr x3, [x0, #2544]
	adds x3, x3, x10
	str x3, [x0, #2544]
	ldr x3, [x0, #2552]
	adcs x3, x3, x12
	str x3, [x0, #2552]
	ldr x2, [x0, #2520]
	str x2, [x0, #2432]
	ldr x2, [x0, #2528]
	str x2, [x0, #2440]
	ldr x2, [x0, #2536]
	str x2, [x0, #2448]
	ldr x2, [x0, #2544]
	str x2, [x0, #2456]
	ldr x2, [x0, #2552]
	str x2, [x0, #2464]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #2352
	add x3, x0, #2392
	add x8, x0, #2512
	movz x9, #5
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #2512]
	ldr x17, [x0, #2664]
	mul x16, x2, x17
	ldr x3, [x0, #2544]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #2552]
	movz x10, #0
	ldr x2, [x0, #2568]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2512]
	ldr x2, [x0, #2576]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2520]
	ldr x2, [x0, #2584]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2528]
	ldr x2, [x0, #2592]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #2536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #2536]
	ldr x3, [x0, #2544]
	adds x3, x3, x10
	str x3, [x0, #2544]
	ldr x3, [x0, #2552]
	adcs x3, x3, x12
	str x3, [x0, #2552]
	ldr x2, [x0, #2520]
	str x2, [x0, #2392]
	ldr x2, [x0, #2528]
	str x2, [x0, #2400]
	ldr x2, [x0, #2536]
	str x2, [x0, #2408]
	ldr x2, [x0, #2544]
	str x2, [x0, #2416]
	ldr x2, [x0, #2552]
	str x2, [x0, #2424]
	ldr x2, [x0, #2432]
	str x2, [x0, #2352]
	ldr x2, [x0, #2440]
	str x2, [x0, #2360]
	ldr x2, [x0, #2448]
	str x2, [x0, #2368]
	ldr x2, [x0, #2456]
	str x2, [x0, #2376]
	ldr x2, [x0, #2464]
	str x2, [x0, #2384]
	cbnz x19, 20b
	movz x12, #0
	ldr x3, [x0, #2384]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2352]
	ldr x2, [x0, #2568]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2352]
	ldr x3, [x0, #2360]
	ldr x2, [x0, #2576]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2360]
	ldr x3, [x0, #2368]
	ldr x2, [x0, #2584]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2368]
	ldr x3, [x0, #2376]
	ldr x2, [x0, #2592]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2376]
	ldr x3, [x0, #2384]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2384]
	ldr x3, [x0, #2352]
	ldr x2, [x0, #2568]
	subs x3, x3, x2
	str x3, [x0, #2352]
	ldr x3, [x0, #2360]
	ldr x2, [x0, #2576]
	sbcs x3, x3, x2
	str x3, [x0, #2360]
	ldr x3, [x0, #2368]
	ldr x2, [x0, #2584]
	sbcs x3, x3, x2
	str x3, [x0, #2368]
	ldr x3, [x0, #2376]
	ldr x2, [x0, #2592]
	sbcs x3, x3, x2
	str x3, [x0, #2376]
	ldr x3, [x0, #2384]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2384]
	ldr x3, [x0, #2384]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2352]
	ldr x2, [x0, #2568]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2352]
	ldr x3, [x0, #2360]
	ldr x2, [x0, #2576]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2360]
	ldr x3, [x0, #2368]
	ldr x2, [x0, #2584]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2368]
	ldr x3, [x0, #2376]
	ldr x2, [x0, #2592]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2376]
	ldr x3, [x0, #2384]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2384]
	str x12, [x0, #2312]
	str x12, [x0, #2320]
	str x12, [x0, #2328]
	str x12, [x0, #2336]
	movz x7, #0
	ldr x8, [x0, #2312]
	ldr x9, [x0, #2320]
	ldr x10, [x0, #2328]
	ldr x11, [x0, #2336]
	ldr x2, [x0, #2352]
	subs x8, x8, x2
	ldr x2, [x0, #2360]
	sbcs x9, x9, x2
	ldr x2, [x0, #2368]
	sbcs x10, x10, x2
	ldr x2, [x0, #2376]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #2568]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #2576]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #2584]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #2592]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #992]
	str x9, [x0, #1000]
	str x10, [x0, #1008]
	str x11, [x0, #1016]
	movz x12, #0
	ldr x3, [x0, #2304]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2352]
	ldr x2, [x0, #992]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #992]
	ldr x1, [x0, #2360]
	ldr x2, [x0, #1000]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1000]
	ldr x1, [x0, #2368]
	ldr x2, [x0, #1008]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1008]
	ldr x1, [x0, #2376]
	ldr x2, [x0, #1016]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1016]
	ldr x19, [x0, #2560]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

.p2align 6
.globl SYM(vg_inv5)
SYM(vg_inv5):
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #3184]
	movz x11, #1
	movz x12, #0
	movz x1, #1
	movz x19, #13
	ldr x2, [x0, #3192]
	str x2, [x0, #2824]
	ldr x2, [x0, #3200]
	str x2, [x0, #2832]
	ldr x2, [x0, #3208]
	str x2, [x0, #2840]
	ldr x2, [x0, #3216]
	str x2, [x0, #2848]
	ldr x2, [x0, #3224]
	str x2, [x0, #2856]
	str x12, [x0, #2864]
	ldr x2, [x0, #3232]
	str x2, [x0, #2872]
	ldr x2, [x0, #3240]
	str x2, [x0, #2880]
	ldr x2, [x0, #3248]
	str x2, [x0, #2888]
	ldr x2, [x0, #3256]
	str x2, [x0, #2896]
	ldr x2, [x0, #3264]
	str x2, [x0, #2904]
	str x12, [x0, #2912]
	str x12, [x0, #2920]
	str x12, [x0, #2928]
	str x12, [x0, #2936]
	str x12, [x0, #2944]
	str x12, [x0, #2952]
	str x12, [x0, #2960]
	ldr x2, [x0, #3272]
	str x2, [x0, #2968]
	ldr x2, [x0, #3280]
	str x2, [x0, #2976]
	ldr x2, [x0, #3288]
	str x2, [x0, #2984]
	ldr x2, [x0, #3296]
	str x2, [x0, #2992]
	ldr x2, [x0, #3304]
	str x2, [x0, #3000]
	str x12, [x0, #3008]
20:
	sub x19, x19, #1
	movz x11, #1
	movz x12, #0
	ldr x2, [x0, #2824]
	ldr x3, [x0, #2872]
	movz x4, #1
	movz x5, #0
	movz x6, #0
	movz x7, #1
	mov v31.d[0], x30
	bl SYM(vg_divsteps59)
	umov x30, v31.d[0]
	movz x12, #0
	add x2, x0, #2824
	add x3, x0, #2872
	add x8, x0, #3112
	movz x9, #6
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	ldr x2, [x0, #3112]
	ldr x3, [x0, #3120]
	extr x8, x3, x2, #59
	str x8, [x0, #3016]
	ldr x2, [x0, #3120]
	ldr x3, [x0, #3128]
	extr x8, x3, x2, #59
	str x8, [x0, #3024]
	ldr x2, [x0, #3128]
	ldr x3, [x0, #3136]
	extr x8, x3, x2, #59
	str x8, [x0, #3032]
	ldr x2, [x0, #3136]
	ldr x3, [x0, #3144]
	extr x8, x3, x2, #59
	str x8, [x0, #3040]
	ldr x2, [x0, #3144]
	ldr x3, [x0, #3152]
	extr x8, x3, x2, #59
	str x8, [x0, #3048]
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3056]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #2824
	add x3, x0, #2872
	add x8, x0, #3112
	movz x9, #6
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #3112]
	ldr x3, [x0, #3120]
	extr x8, x3, x2, #59
	str x8, [x0, #3064]
	ldr x2, [x0, #3120]
	ldr x3, [x0, #3128]
	extr x8, x3, x2, #59
	str x8, [x0, #3072]
	ldr x2, [x0, #3128]
	ldr x3, [x0, #3136]
	extr x8, x3, x2, #59
	str x8, [x0, #3080]
	ldr x2, [x0, #3136]
	ldr x3, [x0, #3144]
	extr x8, x3, x2, #59
	str x8, [x0, #3088]
	ldr x2, [x0, #3144]
	ldr x3, [x0, #3152]
	extr x8, x3, x2, #59
	str x8, [x0, #3096]
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3104]
	ldr x2, [x0, #3016]
	str x2, [x0, #2824]
	ldr x2, [x0, #3024]
	str x2, [x0, #2832]
	ldr x2, [x0, #3032]
	str x2, [x0, #2840]
	ldr x2, [x0, #3040]
	str x2, [x0, #2848]
	ldr x2, [x0, #3048]
	str x2, [x0, #2856]
	ldr x2, [x0, #3056]
	str x2, [x0, #2864]
	ldr x2, [x0, #3064]
	str x2, [x0, #2872]
	ldr x2, [x0, #3072]
	str x2, [x0, #2880]
	ldr x2, [x0, #3080]
	str x2, [x0, #2888]
	ldr x2, [x0, #3088]
	str x2, [x0, #2896]
	ldr x2, [x0, #3096]
	str x2, [x0, #2904]
	ldr x2, [x0, #3104]
	str x2, [x0, #2912]
	add x2, x0, #2920
	add x3, x0, #2968
	add x8, x0, #3112
	movz x9, #6
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	ldr x2, [x0, #3112]
	ldr x17, [x0, #3312]
	mul x16, x2, x17
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3160]
	movz x10, #0
	ldr x2, [x0, #3192]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #3200]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #3208]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #3216]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3224]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	adds x3, x3, x10
	str x3, [x0, #3152]
	ldr x3, [x0, #3160]
	adcs x3, x3, x12
	str x3, [x0, #3160]
	ldr x2, [x0, #3120]
	str x2, [x0, #3016]
	ldr x2, [x0, #3128]
	str x2, [x0, #3024]
	ldr x2, [x0, #3136]
	str x2, [x0, #3032]
	ldr x2, [x0, #3144]
	str x2, [x0, #3040]
	ldr x2, [x0, #3152]
	str x2, [x0, #3048]
	ldr x2, [x0, #3160]
	str x2, [x0, #3056]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #2920
	add x3, x0, #2968
	add x8, x0, #3112
	movz x9, #6
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #3112]
	ldr x17, [x0, #3312]
	mul x16, x2, x17
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3160]
	movz x10, #0
	ldr x2, [x0, #3192]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #3200]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #3208]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #3216]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3224]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	adds x3, x3, x10
	str x3, [x0, #3152]
	ldr x3, [x0, #3160]
	adcs x3, x3, x12
	str x3, [x0, #3160]
	ldr x2, [x0, #3120]
	str x2, [x0, #2968]
	ldr x2, [x0, #3128]
	str x2, [x0, #2976]
	ldr x2, [x0, #3136]
	str x2, [x0, #2984]
	ldr x2, [x0, #3144]
	str x2, [x0, #2992]
	ldr x2, [x0, #3152]
	str x2, [x0, #3000]
	ldr x2, [x0, #3160]
	str x2, [x0, #3008]
	ldr x2, [x0, #3016]
	str x2, [x0, #2920]
	ldr x2, [x0, #3024]
	str x2, [x0, #2928]
	ldr x2, [x0, #3032]
	str x2, [x0, #2936]
	ldr x2, [x0, #3040]
	str x2, [x0, #2944]
	ldr x2, [x0, #3048]
	str x2, [x0, #2952]
	ldr x2, [x0, #3056]
	str x2, [x0, #2960]
	cbnz x19, 20b
	movz x12, #0
	ldr x3, [x0, #2960]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	subs x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	sbcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	sbcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	sbcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	sbcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2960]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2960]
	str x12, [x0, #2872]
	str x12, [x0, #2880]
	str x12, [x0, #2888]
	str x12, [x0, #2896]
	str x12, [x0, #2904]
	movz x7, #0
	ldr x8, [x0, #2872]
	ldr x9, [x0, #2880]
	ldr x10, [x0, #2888]
	ldr x11, [x0, #2896]
	ldr x12, [x0, #2904]
	ldr x2, [x0, #2920]
	subs x8, x8, x2
	ldr x2, [x0, #2928]
	sbcs x9, x9, x2
	ldr x2, [x0, #2936]
	sbcs x10, x10, x2
	ldr x2, [x0, #2944]
	sbcs x11, x11, x2
	ldr x2, [x0, #2952]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3192]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3200]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3208]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3216]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3224]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #1224]
	str x9, [x0, #1232]
	str x10, [x0, #1240]
	str x11, [x0, #1248]
	str x12, [x0, #1256]
	movz x12, #0
	ldr x3, [x0, #2864]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2920]
	ldr x2, [x0, #1224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #2928]
	ldr x2, [x0, #1232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #2936]
	ldr x2, [x0, #1240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	ldr x1, [x0, #2944]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1248]
	ldr x1, [x0, #2952]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1256]
	ldr x19, [x0, #3184]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

.p2align 6
.globl SYM(vg_inv8)
SYM(vg_inv8):
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #5056]
	str x21, [x0, #5064]
	str x22, [x0, #5072]
	str x23, [x0, #5080]
	str x24, [x0, #5088]
	str x25, [x0, #5096]
	movz x11, #1
	movz x12, #0
	movz x1, #1
	movz x19, #20
	ldr x2, [x0, #5104]
	str x2, [x0, #4480]
	ldr x2, [x0, #5112]
	str x2, [x0, #4488]
	ldr x2, [x0, #5120]
	str x2, [x0, #4496]
	ldr x2, [x0, #5128]
	str x2, [x0, #4504]
	ldr x2, [x0, #5136]
	str x2, [x0, #4512]
	ldr x2, [x0, #5144]
	str x2, [x0, #4520]
	ldr x2, [x0, #5152]
	str x2, [x0, #4528]
	ldr x2, [x0, #5160]
	str x2, [x0, #4536]
	str x12, [x0, #4544]
	ldr x2, [x0, #5168]
	str x2, [x0, #4552]
	ldr x2, [x0, #5176]
	str x2, [x0, #4560]
	ldr x2, [x0, #5184]
	str x2, [x0, #4568]
	ldr x2, [x0, #5192]
	str x2, [x0, #4576]
	ldr x2, [x0, #5200]
	str x2, [x0, #4584]
	ldr x2, [x0, #5208]
	str x2, [x0, #4592]
	ldr x2, [x0, #5216]
	str x2, [x0, #4600]
	ldr x2, [x0, #5224]
	str x2, [x0, #4608]
	str x12, [x0, #4616]
	str x12, [x0, #4624]
	str x12, [x0, #4632]
	str x12, [x0, #4640]
	str x12, [x0, #4648]
	str x12, [x0, #4656]
	str x12, [x0, #4664]
	str x12, [x0, #4672]
	str x12, [x0, #4680]
	str x12, [x0, #4688]
	ldr x2, [x0, #5232]
	str x2, [x0, #4696]
	ldr x2, [x0, #5240]
	str x2, [x0, #4704]
	ldr x2, [x0, #5248]
	str x2, [x0, #4712]
	ldr x2, [x0, #5256]
	str x2, [x0, #4720]
	ldr x2, [x0, #5264]
	str x2, [x0, #4728]
	ldr x2, [x0, #5272]
	str x2, [x0, #4736]
	ldr x2, [x0, #5280]
	str x2, [x0, #4744]
	ldr x2, [x0, #5288]
	str x2, [x0, #4752]
	str x12, [x0, #4760]
20:
	sub x19, x19, #1
	movz x11, #1
	movz x12, #0
	ldr x2, [x0, #4480]
	ldr x3, [x0, #4552]
	movz x4, #1
	movz x5, #0
	movz x6, #0
	movz x7, #1
	mov v31.d[0], x30
	bl SYM(vg_divsteps59)
	umov x30, v31.d[0]
	movz x12, #0
	movz x2, #4480
	add x2, x2, x0
	movz x3, #4552
	add x3, x3, x0
	movz x8, #4912
	add x8, x8, x0
	movz x9, #9
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	ldr x2, [x0, #4912]
	ldr x3, [x0, #4920]
	extr x8, x3, x2, #59
	str x8, [x0, #4768]
	ldr x2, [x0, #4920]
	ldr x3, [x0, #4928]
	extr x8, x3, x2, #59
	str x8, [x0, #4776]
	ldr x2, [x0, #4928]
	ldr x3, [x0, #4936]
	extr x8, x3, x2, #59
	str x8, [x0, #4784]
	ldr x2, [x0, #4936]
	ldr x3, [x0, #4944]
	extr x8, x3, x2, #59
	str x8, [x0, #4792]
	ldr x2, [x0, #4944]
	ldr x3, [x0, #4952]
	extr x8, x3, x2, #59
	str x8, [x0, #4800]
	ldr x2, [x0, #4952]
	ldr x3, [x0, #4960]
	extr x8, x3, x2, #59
	str x8, [x0, #4808]
	ldr x2, [x0, #4960]
	ldr x3, [x0, #4968]
	extr x8, x3, x2, #59
	str x8, [x0, #4816]
	ldr x2, [x0, #4968]
	ldr x3, [x0, #4976]
	extr x8, x3, x2, #59
	str x8, [x0, #4824]
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #4832]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	movz x2, #4480
	add x2, x2, x0
	movz x3, #4552
	add x3, x3, x0
	movz x8, #4912
	add x8, x8, x0
	movz x9, #9
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #4912]
	ldr x3, [x0, #4920]
	extr x8, x3, x2, #59
	str x8, [x0, #4840]
	ldr x2, [x0, #4920]
	ldr x3, [x0, #4928]
	extr x8, x3, x2, #59
	str x8, [x0, #4848]
	ldr x2, [x0, #4928]
	ldr x3, [x0, #4936]
	extr x8, x3, x2, #59
	str x8, [x0, #4856]
	ldr x2, [x0, #4936]
	ldr x3, [x0, #4944]
	extr x8, x3, x2, #59
	str x8, [x0, #4864]
	ldr x2, [x0, #4944]
	ldr x3, [x0, #4952]
	extr x8, x3, x2, #59
	str x8, [x0, #4872]
	ldr x2, [x0, #4952]
	ldr x3, [x0, #4960]
	extr x8, x3, x2, #59
	str x8, [x0, #4880]
	ldr x2, [x0, #4960]
	ldr x3, [x0, #4968]
	extr x8, x3, x2, #59
	str x8, [x0, #4888]
	ldr x2, [x0, #4968]
	ldr x3, [x0, #4976]
	extr x8, x3, x2, #59
	str x8, [x0, #4896]
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #4904]
	ldr x2, [x0, #4768]
	str x2, [x0, #4480]
	ldr x2, [x0, #4776]
	str x2, [x0, #4488]
	ldr x2, [x0, #4784]
	str x2, [x0, #4496]
	ldr x2, [x0, #4792]
	str x2, [x0, #4504]
	ldr x2, [x0, #4800]
	str x2, [x0, #4512]
	ldr x2, [x0, #4808]
	str x2, [x0, #4520]
	ldr x2, [x0, #4816]
	str x2, [x0, #4528]
	ldr x2, [x0, #4824]
	str x2, [x0, #4536]
	ldr x2, [x0, #4832]
	str x2, [x0, #4544]
	ldr x2, [x0, #4840]
	str x2, [x0, #4552]
	ldr x2, [x0, #4848]
	str x2, [x0, #4560]
	ldr x2, [x0, #4856]
	str x2, [x0, #4568]
	ldr x2, [x0, #4864]
	str x2, [x0, #4576]
	ldr x2, [x0, #4872]
	str x2, [x0, #4584]
	ldr x2, [x0, #4880]
	str x2, [x0, #4592]
	ldr x2, [x0, #4888]
	str x2, [x0, #4600]
	ldr x2, [x0, #4896]
	str x2, [x0, #4608]
	ldr x2, [x0, #4904]
	str x2, [x0, #4616]
	movz x2, #4624
	add x2, x2, x0
	movz x3, #4696
	add x3, x3, x0
	movz x8, #4912
	add x8, x8, x0
	movz x9, #9
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	ldr x2, [x0, #4912]
	ldr x17, [x0, #5296]
	mul x16, x2, x17
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #4984]
	movz x10, #0
	ldr x2, [x0, #5104]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #5112]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #5120]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #5128]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #5136]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #5144]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #5152]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #5160]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	adds x3, x3, x10
	str x3, [x0, #4976]
	ldr x3, [x0, #4984]
	adcs x3, x3, x12
	str x3, [x0, #4984]
	ldr x2, [x0, #4920]
	str x2, [x0, #4768]
	ldr x2, [x0, #4928]
	str x2, [x0, #4776]
	ldr x2, [x0, #4936]
	str x2, [x0, #4784]
	ldr x2, [x0, #4944]
	str x2, [x0, #4792]
	ldr x2, [x0, #4952]
	str x2, [x0, #4800]
	ldr x2, [x0, #4960]
	str x2, [x0, #4808]
	ldr x2, [x0, #4968]
	str x2, [x0, #4816]
	ldr x2, [x0, #4976]
	str x2, [x0, #4824]
	ldr x2, [x0, #4984]
	str x2, [x0, #4832]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	movz x2, #4624
	add x2, x2, x0
	movz x3, #4696
	add x3, x3, x0
	movz x8, #4912
	add x8, x8, x0
	movz x9, #9
	mov v31.d[0], x30
	bl SYM(vg_inv_lin)
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #4912]
	ldr x17, [x0, #5296]
	mul x16, x2, x17
	ldr x3, [x0, #4976]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #4984]
	movz x10, #0
	ldr x2, [x0, #5104]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4912]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4912]
	ldr x2, [x0, #5112]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4920]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4920]
	ldr x2, [x0, #5120]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4928]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4928]
	ldr x2, [x0, #5128]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4936]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4936]
	ldr x2, [x0, #5136]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4944]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4944]
	ldr x2, [x0, #5144]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4952]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4952]
	ldr x2, [x0, #5152]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4960]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4960]
	ldr x2, [x0, #5160]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #4968]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #4968]
	ldr x3, [x0, #4976]
	adds x3, x3, x10
	str x3, [x0, #4976]
	ldr x3, [x0, #4984]
	adcs x3, x3, x12
	str x3, [x0, #4984]
	ldr x2, [x0, #4920]
	str x2, [x0, #4696]
	ldr x2, [x0, #4928]
	str x2, [x0, #4704]
	ldr x2, [x0, #4936]
	str x2, [x0, #4712]
	ldr x2, [x0, #4944]
	str x2, [x0, #4720]
	ldr x2, [x0, #4952]
	str x2, [x0, #4728]
	ldr x2, [x0, #4960]
	str x2, [x0, #4736]
	ldr x2, [x0, #4968]
	str x2, [x0, #4744]
	ldr x2, [x0, #4976]
	str x2, [x0, #4752]
	ldr x2, [x0, #4984]
	str x2, [x0, #4760]
	ldr x2, [x0, #4768]
	str x2, [x0, #4624]
	ldr x2, [x0, #4776]
	str x2, [x0, #4632]
	ldr x2, [x0, #4784]
	str x2, [x0, #4640]
	ldr x2, [x0, #4792]
	str x2, [x0, #4648]
	ldr x2, [x0, #4800]
	str x2, [x0, #4656]
	ldr x2, [x0, #4808]
	str x2, [x0, #4664]
	ldr x2, [x0, #4816]
	str x2, [x0, #4672]
	ldr x2, [x0, #4824]
	str x2, [x0, #4680]
	ldr x2, [x0, #4832]
	str x2, [x0, #4688]
	cbnz x19, 20b
	movz x12, #0
	ldr x3, [x0, #4688]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4624]
	ldr x2, [x0, #5104]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4624]
	ldr x3, [x0, #4632]
	ldr x2, [x0, #5112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4632]
	ldr x3, [x0, #4640]
	ldr x2, [x0, #5120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4640]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5144]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5152]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5160]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4624]
	ldr x2, [x0, #5104]
	subs x3, x3, x2
	str x3, [x0, #4624]
	ldr x3, [x0, #4632]
	ldr x2, [x0, #5112]
	sbcs x3, x3, x2
	str x3, [x0, #4632]
	ldr x3, [x0, #4640]
	ldr x2, [x0, #5120]
	sbcs x3, x3, x2
	str x3, [x0, #4640]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5128]
	sbcs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5136]
	sbcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5144]
	sbcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5152]
	sbcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5160]
	sbcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #4688]
	ldr x3, [x0, #4688]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4624]
	ldr x2, [x0, #5104]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4624]
	ldr x3, [x0, #4632]
	ldr x2, [x0, #5112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4632]
	ldr x3, [x0, #4640]
	ldr x2, [x0, #5120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4640]
	ldr x3, [x0, #4648]
	ldr x2, [x0, #5128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4648]
	ldr x3, [x0, #4656]
	ldr x2, [x0, #5136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4656]
	ldr x3, [x0, #4664]
	ldr x2, [x0, #5144]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4664]
	ldr x3, [x0, #4672]
	ldr x2, [x0, #5152]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4672]
	ldr x3, [x0, #4680]
	ldr x2, [x0, #5160]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4680]
	ldr x3, [x0, #4688]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4688]
	str x12, [x0, #4552]
	str x12, [x0, #4560]
	str x12, [x0, #4568]
	str x12, [x0, #4576]
	str x12, [x0, #4584]
	str x12, [x0, #4592]
	str x12, [x0, #4600]
	str x12, [x0, #4608]
	movz x7, #0
	ldr x8, [x0, #4552]
	ldr x9, [x0, #4560]
	ldr x10, [x0, #4568]
	ldr x11, [x0, #4576]
	ldr x12, [x0, #4584]
	ldr x13, [x0, #4592]
	ldr x14, [x0, #4600]
	ldr x15, [x0, #4608]
	ldr x2, [x0, #4624]
	subs x8, x8, x2
	ldr x2, [x0, #4632]
	sbcs x9, x9, x2
	ldr x2, [x0, #4640]
	sbcs x10, x10, x2
	ldr x2, [x0, #4648]
	sbcs x11, x11, x2
	ldr x2, [x0, #4656]
	sbcs x12, x12, x2
	ldr x2, [x0, #4664]
	sbcs x13, x13, x2
	ldr x2, [x0, #4672]
	sbcs x14, x14, x2
	ldr x2, [x0, #4680]
	sbcs x15, x15, x2
	sbc x17, x7, x7
	ldr x2, [x0, #5104]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #5112]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #5120]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #5128]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #5136]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #5144]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #5152]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #5160]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1920]
	str x9, [x0, #1928]
	str x10, [x0, #1936]
	str x11, [x0, #1944]
	str x12, [x0, #1952]
	str x13, [x0, #1960]
	str x14, [x0, #1968]
	str x15, [x0, #1976]
	movz x12, #0
	ldr x3, [x0, #4544]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #4624]
	ldr x2, [x0, #1920]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1920]
	ldr x1, [x0, #4632]
	ldr x2, [x0, #1928]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1928]
	ldr x1, [x0, #4640]
	ldr x2, [x0, #1936]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1936]
	ldr x1, [x0, #4648]
	ldr x2, [x0, #1944]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1944]
	ldr x1, [x0, #4656]
	ldr x2, [x0, #1952]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1952]
	ldr x1, [x0, #4664]
	ldr x2, [x0, #1960]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1960]
	ldr x1, [x0, #4672]
	ldr x2, [x0, #1968]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1968]
	ldr x1, [x0, #4680]
	ldr x2, [x0, #1976]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1976]
	ldr x19, [x0, #5056]
	ldr x21, [x0, #5064]
	ldr x22, [x0, #5072]
	ldr x23, [x0, #5080]
	ldr x24, [x0, #5088]
	ldr x25, [x0, #5096]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

