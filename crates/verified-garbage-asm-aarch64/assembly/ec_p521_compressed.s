// The functions of `src/ec_p521_compressed.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p521_compress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_p521_setup}
	ldr x30, [x0, #56]
	movz x1, #0, lsl #48
	str x1, [x0, #2872]
	movz x1, #16384, lsl #32
	str x1, [x0, #2880]
	movz x1, #0, lsl #48
	str x1, [x0, #2888]
	str x1, [x0, #2896]
	str x1, [x0, #2904]
	str x1, [x0, #2912]
	str x1, [x0, #2920]
	str x1, [x0, #2928]
	str x1, [x0, #2936]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #2944]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #2952]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #2960]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #2968]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #2976]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #2984]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #2992]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #3000]
	movz x1, #77, lsl #0
	str x1, [x0, #3008]
	add x2, x6, #67
	add x17, x2, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2656]
	add x17, x2, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2664]
	add x17, x2, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2672]
	add x17, x2, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2680]
	add x17, x2, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2688]
	add x17, x2, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2696]
	add x17, x2, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2704]
	add x17, x2, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2712]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2720]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v28.d[0], x30
	bl {vg_p521_check_point}
	umov x30, v28.d[0]
	ldr x3, [x0, #3232]
	ldr x1, [x0, #2656]
	movz x2, #1, lsl #0
	and x1, x1, x2
	add x1, x1, #2
	and x1, x1, x3
	strb w1, [x20, #0]
	ldr x1, [x0, #2440]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #59
	str x1, [x17, #0]
	ldr x1, [x0, #2448]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #51
	str x1, [x17, #0]
	ldr x1, [x0, #2456]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #43
	str x1, [x17, #0]
	ldr x1, [x0, #2464]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #35
	str x1, [x17, #0]
	ldr x1, [x0, #2472]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #27
	str x1, [x17, #0]
	ldr x1, [x0, #2480]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #19
	str x1, [x17, #0]
	ldr x1, [x0, #2488]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #11
	str x1, [x17, #0]
	ldr x1, [x0, #2496]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #3
	str x1, [x17, #0]
	ldr x1, [x0, #2504]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x20, #1]
	strb w1, [x20, #2]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ec_p521_decompress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_p521_setup}
	ldr x30, [x0, #56]
	movz x1, #0, lsl #48
	str x1, [x0, #2872]
	movz x1, #16384, lsl #32
	str x1, [x0, #2880]
	movz x1, #0, lsl #48
	str x1, [x0, #2888]
	str x1, [x0, #2896]
	str x1, [x0, #2904]
	str x1, [x0, #2912]
	str x1, [x0, #2920]
	str x1, [x0, #2928]
	str x1, [x0, #2936]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #2944]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #2952]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #2960]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #2968]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #2976]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #2984]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #2992]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #3000]
	movz x1, #77, lsl #0
	str x1, [x0, #3008]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	str x1, [x0, #2368]
	movz x5, #1, lsl #0
	orr x1, x1, x5
	movz x5, #3, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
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
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #2440, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_mul_mod_p}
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
	ldr x1, [x0, #3088]
	str x1, [x0, #2152]
	ldr x1, [x0, #3096]
	str x1, [x0, #2160]
	ldr x1, [x0, #3104]
	str x1, [x0, #2168]
	ldr x1, [x0, #3112]
	str x1, [x0, #2176]
	ldr x1, [x0, #3120]
	str x1, [x0, #2184]
	ldr x1, [x0, #3128]
	str x1, [x0, #2192]
	ldr x1, [x0, #3136]
	str x1, [x0, #2200]
	ldr x1, [x0, #3144]
	str x1, [x0, #2208]
	ldr x1, [x0, #3152]
	str x1, [x0, #2216]
	movz x19, #519, lsl #0
20:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #2152, lsl #0
	movz x2, #2152, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 20b
	mov v29.d[0], x30
	movz x1, #2656, lsl #0
	movz x2, #2152, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #280]
	ldr x9, [x0, #288]
	ldr x10, [x0, #296]
	ldr x11, [x0, #304]
	ldr x12, [x0, #312]
	ldr x13, [x0, #320]
	ldr x14, [x0, #328]
	ldr x15, [x0, #336]
	ldr x21, [x0, #344]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2656]
	subs x8, x8, x2
	ldr x2, [x0, #2664]
	sbcs x9, x9, x2
	ldr x2, [x0, #2672]
	sbcs x10, x10, x2
	ldr x2, [x0, #2680]
	sbcs x11, x11, x2
	ldr x2, [x0, #2688]
	sbcs x12, x12, x2
	ldr x2, [x0, #2696]
	sbcs x13, x13, x2
	ldr x2, [x0, #2704]
	sbcs x14, x14, x2
	ldr x2, [x0, #2712]
	sbcs x15, x15, x2
	ldr x2, [x0, #2720]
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
	str x8, [x0, #2728]
	str x9, [x0, #2736]
	str x10, [x0, #2744]
	str x11, [x0, #2752]
	str x12, [x0, #2760]
	str x13, [x0, #2768]
	str x14, [x0, #2776]
	str x15, [x0, #2784]
	str x21, [x0, #2792]
	ldr x1, [x0, #2656]
	ldr x2, [x0, #2368]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	ldr x1, [x0, #2656]
	ldr x2, [x0, #2728]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2656]
	ldr x1, [x0, #2664]
	ldr x2, [x0, #2736]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2664]
	ldr x1, [x0, #2672]
	ldr x2, [x0, #2744]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2672]
	ldr x1, [x0, #2680]
	ldr x2, [x0, #2752]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2680]
	ldr x1, [x0, #2688]
	ldr x2, [x0, #2760]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2688]
	ldr x1, [x0, #2696]
	ldr x2, [x0, #2768]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2696]
	ldr x1, [x0, #2704]
	ldr x2, [x0, #2776]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2704]
	ldr x1, [x0, #2712]
	ldr x2, [x0, #2784]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2712]
	ldr x1, [x0, #2720]
	ldr x2, [x0, #2792]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2720]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2656, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2584, lsl #0
	movz x3, #2584, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #3016]
	ldr x9, [x0, #3024]
	ldr x10, [x0, #3032]
	ldr x11, [x0, #3040]
	ldr x12, [x0, #3048]
	ldr x13, [x0, #3056]
	ldr x14, [x0, #3064]
	ldr x15, [x0, #3072]
	ldr x21, [x0, #3080]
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
	str x8, [x0, #2800]
	str x9, [x0, #2808]
	str x10, [x0, #2816]
	str x11, [x0, #2824]
	str x12, [x0, #2832]
	str x13, [x0, #2840]
	str x14, [x0, #2848]
	str x15, [x0, #2856]
	str x21, [x0, #2864]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2800]
	ldr x2, [x0, #2808]
	orr x1, x1, x2
	ldr x2, [x0, #2816]
	orr x1, x1, x2
	ldr x2, [x0, #2824]
	orr x1, x1, x2
	ldr x2, [x0, #2832]
	orr x1, x1, x2
	ldr x2, [x0, #2840]
	orr x1, x1, x2
	ldr x2, [x0, #2848]
	orr x1, x1, x2
	ldr x2, [x0, #2856]
	orr x1, x1, x2
	ldr x2, [x0, #2864]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x1, [x0, #2656]
	ldr x2, [x0, #2368]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	movz x7, #0, lsl #0
	add x2, x3, #1
	sub x2, x7, x2
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	movz x1, #4, lsl #0
	and x1, x1, x3
	strb w1, [x20, #0]
	add x6, x20, #1
	ldr x1, [x0, #2440]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #58
	str x1, [x17, #0]
	ldr x1, [x0, #2448]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #50
	str x1, [x17, #0]
	ldr x1, [x0, #2456]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #42
	str x1, [x17, #0]
	ldr x1, [x0, #2464]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #34
	str x1, [x17, #0]
	ldr x1, [x0, #2472]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #26
	str x1, [x17, #0]
	ldr x1, [x0, #2480]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #18
	str x1, [x17, #0]
	ldr x1, [x0, #2488]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #10
	str x1, [x17, #0]
	ldr x1, [x0, #2496]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #2
	str x1, [x17, #0]
	ldr x1, [x0, #2504]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x6, #0]
	strb w1, [x6, #1]
	ldr x1, [x0, #2656]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #124
	str x1, [x17, #0]
	ldr x1, [x0, #2664]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #116
	str x1, [x17, #0]
	ldr x1, [x0, #2672]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #108
	str x1, [x17, #0]
	ldr x1, [x0, #2680]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #100
	str x1, [x17, #0]
	ldr x1, [x0, #2688]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #92
	str x1, [x17, #0]
	ldr x1, [x0, #2696]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #84
	str x1, [x17, #0]
	ldr x1, [x0, #2704]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #76
	str x1, [x17, #0]
	ldr x1, [x0, #2712]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #68
	str x1, [x17, #0]
	ldr x1, [x0, #2720]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x6, #66]
	strb w1, [x6, #67]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v29.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6
