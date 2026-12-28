// The functions of `src/internal/vg_p521_verify_scalars.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_verify_scalars:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	umov x30, v25.d[0]
	add x4, x3, #0
	add x6, x0, #0
	add x3, x2, #0
	add x8, x2, #66
	add x2, x0, #1
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_p521_setup}
	ldr x30, [x0, #56]
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	extr x1, x2, x1, #7
	str x1, [x0, #2368]
	ldr x1, [x0, #2376]
	ldr x2, [x0, #2384]
	extr x1, x2, x1, #7
	str x1, [x0, #2376]
	ldr x1, [x0, #2384]
	ldr x2, [x0, #2392]
	extr x1, x2, x1, #7
	str x1, [x0, #2384]
	ldr x1, [x0, #2392]
	ldr x2, [x0, #2400]
	extr x1, x2, x1, #7
	str x1, [x0, #2392]
	ldr x1, [x0, #2400]
	ldr x2, [x0, #2408]
	extr x1, x2, x1, #7
	str x1, [x0, #2400]
	ldr x1, [x0, #2408]
	ldr x2, [x0, #2416]
	extr x1, x2, x1, #7
	str x1, [x0, #2408]
	ldr x1, [x0, #2416]
	ldr x2, [x0, #2424]
	extr x1, x2, x1, #7
	str x1, [x0, #2416]
	ldr x1, [x0, #2424]
	ldr x2, [x0, #2432]
	extr x1, x2, x1, #7
	str x1, [x0, #2424]
	ldr x1, [x0, #2432]
	lsr x1, x1, #7
	str x1, [x0, #2432]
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
	add x17, x8, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2224]
	add x17, x8, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2232]
	add x17, x8, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2240]
	add x17, x8, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2248]
	add x17, x8, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2256]
	add x17, x8, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2264]
	add x17, x8, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2272]
	add x17, x8, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2280]
	ldr x5, [x8, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2288]
	str xzr, [x0, #2872]
	movz x1, #16384, lsl #32
	str x1, [x0, #2880]
	str xzr, [x0, #2888]
	str xzr, [x0, #2896]
	str xzr, [x0, #2904]
	str xzr, [x0, #2912]
	str xzr, [x0, #2920]
	str xzr, [x0, #2928]
	str xzr, [x0, #2936]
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
	ldr x1, [x0, #2224]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2232]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2240]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2248]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2256]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2264]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2272]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2280]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2288]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #2232]
	orr x1, x1, x2
	ldr x2, [x0, #2240]
	orr x1, x1, x2
	ldr x2, [x0, #2248]
	orr x1, x1, x2
	ldr x2, [x0, #2256]
	orr x1, x1, x2
	ldr x2, [x0, #2264]
	orr x1, x1, x2
	ldr x2, [x0, #2272]
	orr x1, x1, x2
	ldr x2, [x0, #2280]
	orr x1, x1, x2
	ldr x2, [x0, #2288]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2224, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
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
	movz x1, #2944, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2944, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #2872, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #3088, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	dup v25.2d, x30
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
