// The functions of `src/internal/vg_ecdsa_p521_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_sign_k:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_p521_setup}
	ldr x30, [x0, #56]
	ldr x1, [x0, #2440]
	ldr x2, [x0, #2448]
	extr x1, x2, x1, #7
	str x1, [x0, #2440]
	ldr x1, [x0, #2448]
	ldr x2, [x0, #2456]
	extr x1, x2, x1, #7
	str x1, [x0, #2448]
	ldr x1, [x0, #2456]
	ldr x2, [x0, #2464]
	extr x1, x2, x1, #7
	str x1, [x0, #2456]
	ldr x1, [x0, #2464]
	ldr x2, [x0, #2472]
	extr x1, x2, x1, #7
	str x1, [x0, #2464]
	ldr x1, [x0, #2472]
	ldr x2, [x0, #2480]
	extr x1, x2, x1, #7
	str x1, [x0, #2472]
	ldr x1, [x0, #2480]
	ldr x2, [x0, #2488]
	extr x1, x2, x1, #7
	str x1, [x0, #2480]
	ldr x1, [x0, #2488]
	ldr x2, [x0, #2496]
	extr x1, x2, x1, #7
	str x1, [x0, #2488]
	ldr x1, [x0, #2496]
	ldr x2, [x0, #2504]
	extr x1, x2, x1, #7
	str x1, [x0, #2496]
	ldr x1, [x0, #2504]
	lsr x1, x1, #7
	str x1, [x0, #2504]
	movz x19, #72, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #2296]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #3304]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #3305]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #3306]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #3307]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #3308]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #3309]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #3310]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #3311]
	cbnz x19, 20b
	bl {vg_p521_comb}
	ldr x1, [x0, #64]
	str x1, [x0, #3352]
	ldr x1, [x0, #72]
	str x1, [x0, #3360]
	ldr x1, [x0, #80]
	str x1, [x0, #3368]
	ldr x1, [x0, #88]
	str x1, [x0, #3376]
	ldr x1, [x0, #96]
	str x1, [x0, #3384]
	ldr x1, [x0, #104]
	str x1, [x0, #3392]
	ldr x1, [x0, #112]
	str x1, [x0, #3400]
	ldr x1, [x0, #120]
	str x1, [x0, #3408]
	ldr x1, [x0, #128]
	str x1, [x0, #3416]
	ldr x1, [x0, #1216]
	str x1, [x0, #3424]
	ldr x1, [x0, #1224]
	str x1, [x0, #3432]
	ldr x1, [x0, #1232]
	str x1, [x0, #3440]
	ldr x1, [x0, #1240]
	str x1, [x0, #3448]
	ldr x1, [x0, #1248]
	str x1, [x0, #3456]
	ldr x1, [x0, #1256]
	str x1, [x0, #3464]
	ldr x1, [x0, #1264]
	str x1, [x0, #3472]
	ldr x1, [x0, #1272]
	str x1, [x0, #3480]
	ldr x1, [x0, #1280]
	str x1, [x0, #3488]
	str xzr, [x0, #3496]
	str xzr, [x0, #3504]
	str xzr, [x0, #3512]
	movz x1, #128, lsl #16
	str x1, [x0, #3520]
	str xzr, [x0, #3528]
	str xzr, [x0, #3536]
	str xzr, [x0, #3544]
	str xzr, [x0, #3552]
	str xzr, [x0, #3560]
	movz x1, #1, lsl #0
	str x1, [x0, #3568]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2584]
	ldr x9, [x0, #2592]
	ldr x10, [x0, #2600]
	ldr x11, [x0, #2608]
	ldr x12, [x0, #2616]
	ldr x13, [x0, #2624]
	ldr x14, [x0, #2632]
	ldr x15, [x0, #2640]
	ldr x21, [x0, #2648]
	ldr x2, [x0, #280]
	adds x8, x8, x2
	ldr x2, [x0, #288]
	adcs x9, x9, x2
	ldr x2, [x0, #296]
	adcs x10, x10, x2
	ldr x2, [x0, #304]
	adcs x11, x11, x2
	ldr x2, [x0, #312]
	adcs x12, x12, x2
	ldr x2, [x0, #320]
	adcs x13, x13, x2
	ldr x2, [x0, #328]
	adcs x14, x14, x2
	ldr x2, [x0, #336]
	adcs x15, x15, x2
	ldr x2, [x0, #344]
	adcs x21, x21, x2
	adc x22, x7, x7
	ldr x2, [x0, #136]
	subs x1, x8, x2
	ldr x2, [x0, #144]
	sbcs x3, x9, x2
	ldr x2, [x0, #152]
	sbcs x4, x10, x2
	ldr x2, [x0, #160]
	sbcs x5, x11, x2
	ldr x2, [x0, #168]
	sbcs x6, x12, x2
	ldr x2, [x0, #176]
	sbcs x16, x13, x2
	ldr x2, [x0, #184]
	sbcs x17, x14, x2
	ldr x2, [x0, #192]
	sbcs x24, x15, x2
	ldr x2, [x0, #200]
	sbcs x25, x21, x2
	sbcs x2, x22, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	csel x21, x25, x21, hs
	str x8, [x0, #2656]
	str x9, [x0, #2664]
	str x10, [x0, #2672]
	str x11, [x0, #2680]
	str x12, [x0, #2688]
	str x13, [x0, #2696]
	str x14, [x0, #2704]
	str x15, [x0, #2712]
	str x21, [x0, #2720]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2376]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2384]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2392]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2400]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2408]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2416]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2424]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2432]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	orr x1, x1, x2
	ldr x2, [x0, #2384]
	orr x1, x1, x2
	ldr x2, [x0, #2392]
	orr x1, x1, x2
	ldr x2, [x0, #2400]
	orr x1, x1, x2
	ldr x2, [x0, #2408]
	orr x1, x1, x2
	ldr x2, [x0, #2416]
	orr x1, x1, x2
	ldr x2, [x0, #2424]
	orr x1, x1, x2
	ldr x2, [x0, #2432]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2304]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2312]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2320]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2328]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2336]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2344]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2352]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2360]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #2304]
	orr x1, x1, x2
	ldr x2, [x0, #2312]
	orr x1, x1, x2
	ldr x2, [x0, #2320]
	orr x1, x1, x2
	ldr x2, [x0, #2328]
	orr x1, x1, x2
	ldr x2, [x0, #2336]
	orr x1, x1, x2
	ldr x2, [x0, #2344]
	orr x1, x1, x2
	ldr x2, [x0, #2352]
	orr x1, x1, x2
	ldr x2, [x0, #2360]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2656]
	ldr x2, [x0, #2664]
	orr x1, x1, x2
	ldr x2, [x0, #2672]
	orr x1, x1, x2
	ldr x2, [x0, #2680]
	orr x1, x1, x2
	ldr x2, [x0, #2688]
	orr x1, x1, x2
	ldr x2, [x0, #2696]
	orr x1, x1, x2
	ldr x2, [x0, #2704]
	orr x1, x1, x2
	ldr x2, [x0, #2712]
	orr x1, x1, x2
	ldr x2, [x0, #2720]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x1, [x0, #136]
	str x1, [x0, #3352]
	ldr x1, [x0, #144]
	str x1, [x0, #3360]
	ldr x1, [x0, #152]
	str x1, [x0, #3368]
	ldr x1, [x0, #160]
	str x1, [x0, #3376]
	ldr x1, [x0, #168]
	str x1, [x0, #3384]
	ldr x1, [x0, #176]
	str x1, [x0, #3392]
	ldr x1, [x0, #184]
	str x1, [x0, #3400]
	ldr x1, [x0, #192]
	str x1, [x0, #3408]
	ldr x1, [x0, #200]
	str x1, [x0, #3416]
	ldr x1, [x0, #2728]
	str x1, [x0, #3424]
	ldr x1, [x0, #2736]
	str x1, [x0, #3432]
	ldr x1, [x0, #2744]
	str x1, [x0, #3440]
	ldr x1, [x0, #2752]
	str x1, [x0, #3448]
	ldr x1, [x0, #2760]
	str x1, [x0, #3456]
	ldr x1, [x0, #2768]
	str x1, [x0, #3464]
	ldr x1, [x0, #2776]
	str x1, [x0, #3472]
	ldr x1, [x0, #2784]
	str x1, [x0, #3480]
	ldr x1, [x0, #2792]
	str x1, [x0, #3488]
	movz x1, #17303, lsl #0
	movk x1, #3294, lsl #16
	movk x1, #27050, lsl #32
	movk x1, #30684, lsl #48
	str x1, [x0, #3496]
	movz x1, #4984, lsl #0
	movk x1, #45568, lsl #16
	movk x1, #43093, lsl #32
	movk x1, #30410, lsl #48
	str x1, [x0, #3504]
	movz x1, #40140, lsl #0
	movk x1, #25439, lsl #16
	movk x1, #6621, lsl #32
	movk x1, #53496, lsl #48
	str x1, [x0, #3512]
	movz x1, #27766, lsl #0
	movk x1, #54997, lsl #16
	movk x1, #33521, lsl #32
	movk x1, #25016, lsl #48
	str x1, [x0, #3520]
	movz x1, #37505, lsl #0
	movk x1, #47494, lsl #16
	movk x1, #14080, lsl #32
	movk x1, #35339, lsl #48
	str x1, [x0, #3528]
	movz x1, #55178, lsl #0
	movk x1, #31233, lsl #16
	movk x1, #47362, lsl #32
	movk x1, #37775, lsl #48
	str x1, [x0, #3536]
	movz x1, #45148, lsl #0
	movk x1, #56391, lsl #16
	movk x1, #32186, lsl #32
	movk x1, #60124, lsl #48
	str x1, [x0, #3544]
	movz x1, #34158, lsl #0
	movk x1, #59298, lsl #16
	movk x1, #31135, lsl #32
	movk x1, #51919, lsl #48
	str x1, [x0, #3552]
	movz x1, #337, lsl #0
	str x1, [x0, #3560]
	movz x1, #38343, lsl #0
	movk x1, #31145, lsl #16
	movk x1, #23757, lsl #32
	movk x1, #7471, lsl #48
	str x1, [x0, #3568]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2800, lsl #0
	movz x2, #2656, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2440, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #3016]
	ldr x9, [x0, #3024]
	ldr x10, [x0, #3032]
	ldr x11, [x0, #3040]
	ldr x12, [x0, #3048]
	ldr x13, [x0, #3056]
	ldr x14, [x0, #3064]
	ldr x15, [x0, #3072]
	ldr x21, [x0, #3080]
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
	adc x22, x7, x7
	ldr x2, [x0, #136]
	subs x1, x8, x2
	ldr x2, [x0, #144]
	sbcs x3, x9, x2
	ldr x2, [x0, #152]
	sbcs x4, x10, x2
	ldr x2, [x0, #160]
	sbcs x5, x11, x2
	ldr x2, [x0, #168]
	sbcs x6, x12, x2
	ldr x2, [x0, #176]
	sbcs x16, x13, x2
	ldr x2, [x0, #184]
	sbcs x17, x14, x2
	ldr x2, [x0, #192]
	sbcs x24, x15, x2
	ldr x2, [x0, #200]
	sbcs x25, x21, x2
	sbcs x2, x22, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	csel x21, x25, x21, hs
	str x8, [x0, #3016]
	str x9, [x0, #3024]
	str x10, [x0, #3032]
	str x11, [x0, #3040]
	str x12, [x0, #3048]
	str x13, [x0, #3056]
	str x14, [x0, #3064]
	str x15, [x0, #3072]
	str x21, [x0, #3080]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #2152, lsl #0
	movz x3, #3016, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3160, lsl #0
	movz x2, #3088, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #3160]
	ldr x2, [x0, #3168]
	orr x1, x1, x2
	ldr x2, [x0, #3176]
	orr x1, x1, x2
	ldr x2, [x0, #3184]
	orr x1, x1, x2
	ldr x2, [x0, #3192]
	orr x1, x1, x2
	ldr x2, [x0, #3200]
	orr x1, x1, x2
	ldr x2, [x0, #3208]
	orr x1, x1, x2
	ldr x2, [x0, #3216]
	orr x1, x1, x2
	ldr x2, [x0, #3224]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldr x1, [x0, #2656]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #58
	str x1, [x17, #0]
	ldr x1, [x0, #2664]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #50
	str x1, [x17, #0]
	ldr x1, [x0, #2672]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #42
	str x1, [x17, #0]
	ldr x1, [x0, #2680]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #34
	str x1, [x17, #0]
	ldr x1, [x0, #2688]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #26
	str x1, [x17, #0]
	ldr x1, [x0, #2696]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #18
	str x1, [x17, #0]
	ldr x1, [x0, #2704]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #10
	str x1, [x17, #0]
	ldr x1, [x0, #2712]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #2
	str x1, [x17, #0]
	ldr x1, [x0, #2720]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x20, #0]
	strb w1, [x20, #1]
	ldr x1, [x0, #3160]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #124
	str x1, [x17, #0]
	ldr x1, [x0, #3168]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #116
	str x1, [x17, #0]
	ldr x1, [x0, #3176]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #108
	str x1, [x17, #0]
	ldr x1, [x0, #3184]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #100
	str x1, [x17, #0]
	ldr x1, [x0, #3192]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #92
	str x1, [x17, #0]
	ldr x1, [x0, #3200]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #84
	str x1, [x17, #0]
	ldr x1, [x0, #3208]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #76
	str x1, [x17, #0]
	ldr x1, [x0, #3216]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #68
	str x1, [x17, #0]
	ldr x1, [x0, #3224]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x20, #66]
	strb w1, [x20, #67]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
