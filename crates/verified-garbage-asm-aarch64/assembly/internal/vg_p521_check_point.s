// The functions of `src/internal/vg_p521_check_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_check_point:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v24.d[0], x21
	mov v24.d[1], x22
	mov v25.d[0], x23
	mov v25.d[1], x24
	mov v26.d[0], x25
	movz x7, #0, lsl #0
	ldr x1, [x0, #2440]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #2448]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #2456]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #2464]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #2472]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #2480]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #2488]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #2496]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #2504]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2656]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #2664]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #2672]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #2680]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #2688]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #2696]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #2704]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #2712]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #2720]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #2440, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2656, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2584, lsl #0
	movz x3, #2584, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #496, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #3088]
	ldr x9, [x0, #3096]
	ldr x10, [x0, #3104]
	ldr x11, [x0, #3112]
	ldr x12, [x0, #3120]
	ldr x13, [x0, #3128]
	ldr x14, [x0, #3136]
	ldr x15, [x0, #3144]
	ldr x21, [x0, #3152]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3016]
	adds x8, x8, x2
	ldr x2, [x0, #3024]
	adcs x9, x9, x2
	ldr x2, [x0, #3032]
	adcs x10, x10, x2
	ldr x2, [x0, #3040]
	adcs x11, x11, x2
	ldr x2, [x0, #3048]
	adcs x12, x12, x2
	ldr x2, [x0, #3056]
	adcs x13, x13, x2
	ldr x2, [x0, #3064]
	adcs x14, x14, x2
	ldr x2, [x0, #3072]
	adcs x15, x15, x2
	ldr x2, [x0, #3080]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #2800]
	str x9, [x0, #2808]
	str x10, [x0, #2816]
	str x11, [x0, #2824]
	str x12, [x0, #2832]
	str x13, [x0, #2840]
	str x14, [x0, #2848]
	str x15, [x0, #2856]
	str x21, [x0, #2864]
	ldr x8, [x0, #2800]
	ldr x9, [x0, #2808]
	ldr x10, [x0, #2816]
	ldr x11, [x0, #2824]
	ldr x12, [x0, #2832]
	ldr x13, [x0, #2840]
	ldr x14, [x0, #2848]
	ldr x15, [x0, #2856]
	ldr x21, [x0, #2864]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2944]
	adds x8, x8, x2
	ldr x2, [x0, #2952]
	adcs x9, x9, x2
	ldr x2, [x0, #2960]
	adcs x10, x10, x2
	ldr x2, [x0, #2968]
	adcs x11, x11, x2
	ldr x2, [x0, #2976]
	adcs x12, x12, x2
	ldr x2, [x0, #2984]
	adcs x13, x13, x2
	ldr x2, [x0, #2992]
	adcs x14, x14, x2
	ldr x2, [x0, #3000]
	adcs x15, x15, x2
	ldr x2, [x0, #3008]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #3088]
	str x9, [x0, #3096]
	str x10, [x0, #3104]
	str x11, [x0, #3112]
	str x12, [x0, #3120]
	str x13, [x0, #3128]
	str x14, [x0, #3136]
	str x15, [x0, #3144]
	str x21, [x0, #3152]
	ldr x8, [x0, #2728]
	ldr x9, [x0, #2736]
	ldr x10, [x0, #2744]
	ldr x11, [x0, #2752]
	ldr x12, [x0, #2760]
	ldr x13, [x0, #2768]
	ldr x14, [x0, #2776]
	ldr x15, [x0, #2784]
	ldr x21, [x0, #2792]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3088]
	subs x8, x8, x2
	ldr x2, [x0, #3096]
	sbcs x9, x9, x2
	ldr x2, [x0, #3104]
	sbcs x10, x10, x2
	ldr x2, [x0, #3112]
	sbcs x11, x11, x2
	ldr x2, [x0, #3120]
	sbcs x12, x12, x2
	ldr x2, [x0, #3128]
	sbcs x13, x13, x2
	ldr x2, [x0, #3136]
	sbcs x14, x14, x2
	ldr x2, [x0, #3144]
	sbcs x15, x15, x2
	ldr x2, [x0, #3152]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #3016]
	str x9, [x0, #3024]
	str x10, [x0, #3032]
	str x11, [x0, #3040]
	str x12, [x0, #3048]
	str x13, [x0, #3056]
	str x14, [x0, #3064]
	str x15, [x0, #3072]
	str x21, [x0, #3080]
	movz x7, #0, lsl #0
	ldr x1, [x0, #3016]
	ldr x2, [x0, #3024]
	orr x1, x1, x2
	ldr x2, [x0, #3032]
	orr x1, x1, x2
	ldr x2, [x0, #3040]
	orr x1, x1, x2
	ldr x2, [x0, #3048]
	orr x1, x1, x2
	ldr x2, [x0, #3056]
	orr x1, x1, x2
	ldr x2, [x0, #3064]
	orr x1, x1, x2
	ldr x2, [x0, #3072]
	orr x1, x1, x2
	ldr x2, [x0, #3080]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldr x1, [x0, #640]
	ldr x2, [x0, #2512]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2800]
	ldr x1, [x0, #648]
	ldr x2, [x0, #2520]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2808]
	ldr x1, [x0, #656]
	ldr x2, [x0, #2528]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2816]
	ldr x1, [x0, #664]
	ldr x2, [x0, #2536]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2824]
	ldr x1, [x0, #672]
	ldr x2, [x0, #2544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2832]
	ldr x1, [x0, #680]
	ldr x2, [x0, #2552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2840]
	ldr x1, [x0, #688]
	ldr x2, [x0, #2560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2848]
	ldr x1, [x0, #696]
	ldr x2, [x0, #2568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2856]
	ldr x1, [x0, #704]
	ldr x2, [x0, #2576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2864]
	ldr x1, [x0, #712]
	ldr x2, [x0, #2584]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3160]
	ldr x1, [x0, #720]
	ldr x2, [x0, #2592]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3168]
	ldr x1, [x0, #728]
	ldr x2, [x0, #2600]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3176]
	ldr x1, [x0, #736]
	ldr x2, [x0, #2608]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3184]
	ldr x1, [x0, #744]
	ldr x2, [x0, #2616]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3192]
	ldr x1, [x0, #752]
	ldr x2, [x0, #2624]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3200]
	ldr x1, [x0, #760]
	ldr x2, [x0, #2632]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3208]
	ldr x1, [x0, #768]
	ldr x2, [x0, #2640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3216]
	ldr x1, [x0, #776]
	ldr x2, [x0, #2648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3224]
	umov x21, v24.d[0]
	umov x22, v24.d[1]
	umov x23, v25.d[0]
	umov x24, v25.d[1]
	umov x25, v26.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
