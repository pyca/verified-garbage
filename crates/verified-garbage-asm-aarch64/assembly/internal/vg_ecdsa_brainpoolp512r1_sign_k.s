// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp512r1_setup}
	ldr x30, [x0, #56]
	movz x19, #64, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #2048]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #2944]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #2945]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #2946]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #2947]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #2948]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #2949]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #2950]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #2951]
	cbnz x19, 20b
	bl {vg_brainpoolp512r1_comb}
	ldr x1, [x0, #64]
	str x1, [x0, #5104]
	ldr x1, [x0, #72]
	str x1, [x0, #5112]
	ldr x1, [x0, #80]
	str x1, [x0, #5120]
	ldr x1, [x0, #88]
	str x1, [x0, #5128]
	ldr x1, [x0, #96]
	str x1, [x0, #5136]
	ldr x1, [x0, #104]
	str x1, [x0, #5144]
	ldr x1, [x0, #112]
	str x1, [x0, #5152]
	ldr x1, [x0, #120]
	str x1, [x0, #5160]
	ldr x1, [x0, #1088]
	str x1, [x0, #5168]
	ldr x1, [x0, #1096]
	str x1, [x0, #5176]
	ldr x1, [x0, #1104]
	str x1, [x0, #5184]
	ldr x1, [x0, #1112]
	str x1, [x0, #5192]
	ldr x1, [x0, #1120]
	str x1, [x0, #5200]
	ldr x1, [x0, #1128]
	str x1, [x0, #5208]
	ldr x1, [x0, #1136]
	str x1, [x0, #5216]
	ldr x1, [x0, #1144]
	str x1, [x0, #5224]
	movz x1, #17927, lsl #0
	movk x1, #2987, lsl #16
	movk x1, #14011, lsl #32
	movk x1, #60822, lsl #48
	str x1, [x0, #5232]
	movz x1, #12208, lsl #0
	movk x1, #25545, lsl #16
	movk x1, #10016, lsl #32
	movk x1, #50565, lsl #48
	str x1, [x0, #5240]
	movz x1, #46531, lsl #0
	movk x1, #61561, lsl #16
	movk x1, #1883, lsl #32
	movk x1, #55929, lsl #48
	str x1, [x0, #5248]
	movz x1, #52814, lsl #0
	movk x1, #24840, lsl #16
	movk x1, #11861, lsl #32
	movk x1, #20564, lsl #48
	str x1, [x0, #5256]
	movz x1, #36563, lsl #0
	movk x1, #45517, lsl #16
	movk x1, #42416, lsl #32
	movk x1, #25230, lsl #48
	str x1, [x0, #5264]
	movz x1, #34839, lsl #0
	movk x1, #15907, lsl #16
	movk x1, #42313, lsl #32
	movk x1, #51647, lsl #48
	str x1, [x0, #5272]
	movz x1, #40824, lsl #0
	movk x1, #38954, lsl #16
	movk x1, #28918, lsl #32
	movk x1, #27597, lsl #48
	str x1, [x0, #5280]
	movz x1, #61133, lsl #0
	movk x1, #27180, lsl #16
	movk x1, #53277, lsl #32
	movk x1, #22380, lsl #48
	str x1, [x0, #5288]
	movz x1, #61381, lsl #0
	movk x1, #32137, lsl #16
	movk x1, #12832, lsl #32
	movk x1, #33691, lsl #48
	str x1, [x0, #5296]
	mov v29.d[0], x30
	bl {vg_inv8}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2240
	add x25, x0, #960
	add x24, x0, #1920
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2304
	add x25, x0, #2240
	add x24, x0, #320
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2304]
	ldr x9, [x0, #2312]
	ldr x10, [x0, #2320]
	ldr x11, [x0, #2328]
	ldr x12, [x0, #2336]
	ldr x13, [x0, #2344]
	ldr x14, [x0, #2352]
	ldr x15, [x0, #2360]
	ldr x2, [x0, #256]
	adds x8, x8, x2
	ldr x2, [x0, #264]
	adcs x9, x9, x2
	ldr x2, [x0, #272]
	adcs x10, x10, x2
	ldr x2, [x0, #280]
	adcs x11, x11, x2
	ldr x2, [x0, #288]
	adcs x12, x12, x2
	ldr x2, [x0, #296]
	adcs x13, x13, x2
	ldr x2, [x0, #304]
	adcs x14, x14, x2
	ldr x2, [x0, #312]
	adcs x15, x15, x2
	adc x21, x7, x7
	ldr x2, [x0, #128]
	subs x1, x8, x2
	ldr x2, [x0, #136]
	sbcs x3, x9, x2
	ldr x2, [x0, #144]
	sbcs x4, x10, x2
	ldr x2, [x0, #152]
	sbcs x5, x11, x2
	ldr x2, [x0, #160]
	sbcs x6, x12, x2
	ldr x2, [x0, #168]
	sbcs x16, x13, x2
	ldr x2, [x0, #176]
	sbcs x17, x14, x2
	ldr x2, [x0, #184]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #2368]
	str x9, [x0, #2376]
	str x10, [x0, #2384]
	str x11, [x0, #2392]
	str x12, [x0, #2400]
	str x13, [x0, #2408]
	str x14, [x0, #2416]
	str x15, [x0, #2424]
	mov v29.d[0], x30
	movz x1, #2432, lsl #0
	movz x2, #2048, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2112]
	ldr x2, [x0, #128]
	subs x16, x1, x2
	ldr x1, [x0, #2120]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #2128]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2136]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2144]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2152]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2160]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2168]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2112]
	ldr x2, [x0, #2120]
	orr x1, x1, x2
	ldr x2, [x0, #2128]
	orr x1, x1, x2
	ldr x2, [x0, #2136]
	orr x1, x1, x2
	ldr x2, [x0, #2144]
	orr x1, x1, x2
	ldr x2, [x0, #2152]
	orr x1, x1, x2
	ldr x2, [x0, #2160]
	orr x1, x1, x2
	ldr x2, [x0, #2168]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2048]
	ldr x2, [x0, #128]
	subs x16, x1, x2
	ldr x1, [x0, #2056]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #2064]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2072]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2080]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2088]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2096]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2104]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2048]
	ldr x2, [x0, #2056]
	orr x1, x1, x2
	ldr x2, [x0, #2064]
	orr x1, x1, x2
	ldr x2, [x0, #2072]
	orr x1, x1, x2
	ldr x2, [x0, #2080]
	orr x1, x1, x2
	ldr x2, [x0, #2088]
	orr x1, x1, x2
	ldr x2, [x0, #2096]
	orr x1, x1, x2
	ldr x2, [x0, #2104]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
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
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x1, [x0, #128]
	str x1, [x0, #5104]
	ldr x1, [x0, #136]
	str x1, [x0, #5112]
	ldr x1, [x0, #144]
	str x1, [x0, #5120]
	ldr x1, [x0, #152]
	str x1, [x0, #5128]
	ldr x1, [x0, #160]
	str x1, [x0, #5136]
	ldr x1, [x0, #168]
	str x1, [x0, #5144]
	ldr x1, [x0, #176]
	str x1, [x0, #5152]
	ldr x1, [x0, #184]
	str x1, [x0, #5160]
	ldr x1, [x0, #2432]
	str x1, [x0, #5168]
	ldr x1, [x0, #2440]
	str x1, [x0, #5176]
	ldr x1, [x0, #2448]
	str x1, [x0, #5184]
	ldr x1, [x0, #2456]
	str x1, [x0, #5192]
	ldr x1, [x0, #2464]
	str x1, [x0, #5200]
	ldr x1, [x0, #2472]
	str x1, [x0, #5208]
	ldr x1, [x0, #2480]
	str x1, [x0, #5216]
	ldr x1, [x0, #2488]
	str x1, [x0, #5224]
	movz x1, #23137, lsl #0
	movk x1, #42909, lsl #16
	movk x1, #12716, lsl #32
	movk x1, #13768, lsl #48
	str x1, [x0, #5232]
	movz x1, #13981, lsl #0
	movk x1, #63503, lsl #16
	movk x1, #24776, lsl #32
	movk x1, #29148, lsl #48
	str x1, [x0, #5240]
	movz x1, #6635, lsl #0
	movk x1, #25198, lsl #16
	movk x1, #41306, lsl #32
	movk x1, #53575, lsl #48
	str x1, [x0, #5248]
	movz x1, #16923, lsl #0
	movk x1, #8861, lsl #16
	movk x1, #20688, lsl #32
	movk x1, #9155, lsl #48
	str x1, [x0, #5256]
	movz x1, #15267, lsl #0
	movk x1, #21189, lsl #16
	movk x1, #45852, lsl #32
	movk x1, #34897, lsl #48
	str x1, [x0, #5264]
	movz x1, #8244, lsl #0
	movk x1, #43056, lsl #16
	movk x1, #9212, lsl #32
	movk x1, #34668, lsl #48
	str x1, [x0, #5272]
	movz x1, #21249, lsl #0
	movk x1, #60408, lsl #16
	movk x1, #60423, lsl #32
	movk x1, #11983, lsl #48
	str x1, [x0, #5280]
	movz x1, #59907, lsl #0
	movk x1, #54559, lsl #16
	movk x1, #21418, lsl #32
	movk x1, #11579, lsl #48
	str x1, [x0, #5288]
	movz x1, #28711, lsl #0
	movk x1, #3867, lsl #16
	movk x1, #21535, lsl #32
	movk x1, #44361, lsl #48
	str x1, [x0, #5296]
	mov v29.d[0], x30
	bl {vg_inv8}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2496, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2560, lsl #0
	movz x2, #2112, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2624, lsl #0
	movz x2, #2176, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2688, lsl #0
	movz x2, #2496, lsl #0
	movz x3, #2560, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2688]
	ldr x9, [x0, #2696]
	ldr x10, [x0, #2704]
	ldr x11, [x0, #2712]
	ldr x12, [x0, #2720]
	ldr x13, [x0, #2728]
	ldr x14, [x0, #2736]
	ldr x15, [x0, #2744]
	ldr x2, [x0, #2624]
	adds x8, x8, x2
	ldr x2, [x0, #2632]
	adcs x9, x9, x2
	ldr x2, [x0, #2640]
	adcs x10, x10, x2
	ldr x2, [x0, #2648]
	adcs x11, x11, x2
	ldr x2, [x0, #2656]
	adcs x12, x12, x2
	ldr x2, [x0, #2664]
	adcs x13, x13, x2
	ldr x2, [x0, #2672]
	adcs x14, x14, x2
	ldr x2, [x0, #2680]
	adcs x15, x15, x2
	adc x21, x7, x7
	ldr x2, [x0, #128]
	subs x1, x8, x2
	ldr x2, [x0, #136]
	sbcs x3, x9, x2
	ldr x2, [x0, #144]
	sbcs x4, x10, x2
	ldr x2, [x0, #152]
	sbcs x5, x11, x2
	ldr x2, [x0, #160]
	sbcs x6, x12, x2
	ldr x2, [x0, #168]
	sbcs x16, x13, x2
	ldr x2, [x0, #176]
	sbcs x17, x14, x2
	ldr x2, [x0, #184]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #2688]
	str x9, [x0, #2696]
	str x10, [x0, #2704]
	str x11, [x0, #2712]
	str x12, [x0, #2720]
	str x13, [x0, #2728]
	str x14, [x0, #2736]
	str x15, [x0, #2744]
	mov v29.d[0], x30
	movz x1, #2752, lsl #0
	movz x2, #1920, lsl #0
	movz x3, #2688, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2816, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #320, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2816]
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
	ldr x2, [x0, #2872]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x3, [x0, #2880]
	ldr x1, [x0, #2368]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #56]
	ldr x1, [x0, #2376]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldr x1, [x0, #2384]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldr x1, [x0, #2392]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #2400]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #2408]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #2416]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #2424]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x1, [x0, #2816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #120]
	ldr x1, [x0, #2824]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #112]
	ldr x1, [x0, #2832]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #104]
	ldr x1, [x0, #2840]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #96]
	ldr x1, [x0, #2848]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #88]
	ldr x1, [x0, #2856]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #80]
	ldr x1, [x0, #2864]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #72]
	ldr x1, [x0, #2872]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #64]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
