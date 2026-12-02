// The functions of `src/ec_brainpoolp512r1_compressed.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_compress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp512r1_setup}
	ldr x30, [x0, #56]
	movz x1, #61957, lsl #0
	movk x1, #24920, lsl #16
	movk x1, #5194, lsl #32
	movk x1, #18861, lsl #48
	str x1, [x0, #2560]
	movz x1, #30981, lsl #0
	movk x1, #10005, lsl #16
	movk x1, #45360, lsl #32
	movk x1, #31039, lsl #48
	str x1, [x0, #2568]
	movz x1, #65491, lsl #0
	movk x1, #36954, lsl #16
	movk x1, #63932, lsl #32
	movk x1, #21431, lsl #48
	str x1, [x0, #2576]
	movz x1, #18981, lsl #0
	movk x1, #33617, lsl #16
	movk x1, #39543, lsl #32
	movk x1, #57537, lsl #48
	str x1, [x0, #2584]
	movz x1, #32855, lsl #0
	movk x1, #54665, lsl #16
	movk x1, #28632, lsl #32
	movk x1, #6472, lsl #48
	str x1, [x0, #2592]
	movz x1, #65411, lsl #0
	movk x1, #54315, lsl #16
	movk x1, #43615, lsl #32
	movk x1, #41325, lsl #48
	str x1, [x0, #2600]
	movz x1, #61132, lsl #0
	movk x1, #8278, lsl #16
	movk x1, #6464, lsl #32
	movk x1, #8238, lsl #48
	str x1, [x0, #2608]
	movz x1, #25680, lsl #0
	movk x1, #43519, lsl #16
	movk x1, #40197, lsl #32
	movk x1, #15436, lsl #48
	str x1, [x0, #2616]
	movz x1, #10804, lsl #0
	movk x1, #8425, lsl #16
	movk x1, #33686, lsl #32
	movk x1, #20606, lsl #48
	str x1, [x0, #2624]
	movz x1, #23092, lsl #0
	movk x1, #58766, lsl #16
	movk x1, #25543, lsl #32
	movk x1, #155, lsl #48
	str x1, [x0, #2632]
	movz x1, #9386, lsl #0
	movk x1, #11655, lsl #16
	movk x1, #42070, lsl #32
	movk x1, #57707, lsl #48
	str x1, [x0, #2640]
	movz x1, #48642, lsl #0
	movk x1, #39031, lsl #16
	movk x1, #12520, lsl #32
	movk x1, #51006, lsl #48
	str x1, [x0, #2648]
	movz x1, #9267, lsl #0
	movk x1, #65058, lsl #16
	movk x1, #3171, lsl #32
	movk x1, #38880, lsl #48
	str x1, [x0, #2656]
	movz x1, #55325, lsl #0
	movk x1, #27927, lsl #16
	movk x1, #22444, lsl #32
	movk x1, #52186, lsl #48
	str x1, [x0, #2664]
	movz x1, #43682, lsl #0
	movk x1, #2997, lsl #16
	movk x1, #4773, lsl #32
	movk x1, #25635, lsl #48
	str x1, [x0, #2672]
	movz x1, #36519, lsl #0
	movk x1, #18206, lsl #16
	movk x1, #43956, lsl #32
	movk x1, #27210, lsl #48
	str x1, [x0, #2680]
	add x2, x6, #65
	ldr x5, [x2, #56]
	rev x5, x5
	str x5, [x0, #2368]
	ldr x5, [x2, #48]
	rev x5, x5
	str x5, [x0, #2376]
	ldr x5, [x2, #40]
	rev x5, x5
	str x5, [x0, #2384]
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #2392]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #2400]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #2408]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #2416]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #2424]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	mov v28.d[0], x30
	bl {vg_brainpoolp512r1_check_point}
	umov x30, v28.d[0]
	ldr x3, [x0, #2880]
	ldr x1, [x0, #2368]
	movz x2, #1, lsl #0
	and x1, x1, x2
	add x1, x1, #2
	and x1, x1, x3
	strb w1, [x20, #0]
	ldr x1, [x0, #2176]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #57
	str x1, [x17, #0]
	ldr x1, [x0, #2184]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #49
	str x1, [x17, #0]
	ldr x1, [x0, #2192]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #41
	str x1, [x17, #0]
	ldr x1, [x0, #2200]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #33
	str x1, [x17, #0]
	ldr x1, [x0, #2208]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #25
	str x1, [x17, #0]
	ldr x1, [x0, #2216]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #17
	str x1, [x17, #0]
	ldr x1, [x0, #2224]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #9
	str x1, [x17, #0]
	ldr x1, [x0, #2232]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #1
	str x1, [x17, #0]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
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
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ec_brainpoolp512r1_decompress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp512r1_setup}
	ldr x30, [x0, #56]
	movz x1, #61957, lsl #0
	movk x1, #24920, lsl #16
	movk x1, #5194, lsl #32
	movk x1, #18861, lsl #48
	str x1, [x0, #2560]
	movz x1, #30981, lsl #0
	movk x1, #10005, lsl #16
	movk x1, #45360, lsl #32
	movk x1, #31039, lsl #48
	str x1, [x0, #2568]
	movz x1, #65491, lsl #0
	movk x1, #36954, lsl #16
	movk x1, #63932, lsl #32
	movk x1, #21431, lsl #48
	str x1, [x0, #2576]
	movz x1, #18981, lsl #0
	movk x1, #33617, lsl #16
	movk x1, #39543, lsl #32
	movk x1, #57537, lsl #48
	str x1, [x0, #2584]
	movz x1, #32855, lsl #0
	movk x1, #54665, lsl #16
	movk x1, #28632, lsl #32
	movk x1, #6472, lsl #48
	str x1, [x0, #2592]
	movz x1, #65411, lsl #0
	movk x1, #54315, lsl #16
	movk x1, #43615, lsl #32
	movk x1, #41325, lsl #48
	str x1, [x0, #2600]
	movz x1, #61132, lsl #0
	movk x1, #8278, lsl #16
	movk x1, #6464, lsl #32
	movk x1, #8238, lsl #48
	str x1, [x0, #2608]
	movz x1, #25680, lsl #0
	movk x1, #43519, lsl #16
	movk x1, #40197, lsl #32
	movk x1, #15436, lsl #48
	str x1, [x0, #2616]
	movz x1, #10804, lsl #0
	movk x1, #8425, lsl #16
	movk x1, #33686, lsl #32
	movk x1, #20606, lsl #48
	str x1, [x0, #2624]
	movz x1, #23092, lsl #0
	movk x1, #58766, lsl #16
	movk x1, #25543, lsl #32
	movk x1, #155, lsl #48
	str x1, [x0, #2632]
	movz x1, #9386, lsl #0
	movk x1, #11655, lsl #16
	movk x1, #42070, lsl #32
	movk x1, #57707, lsl #48
	str x1, [x0, #2640]
	movz x1, #48642, lsl #0
	movk x1, #39031, lsl #16
	movk x1, #12520, lsl #32
	movk x1, #51006, lsl #48
	str x1, [x0, #2648]
	movz x1, #9267, lsl #0
	movk x1, #65058, lsl #16
	movk x1, #3171, lsl #32
	movk x1, #38880, lsl #48
	str x1, [x0, #2656]
	movz x1, #55325, lsl #0
	movk x1, #27927, lsl #16
	movk x1, #22444, lsl #32
	movk x1, #52186, lsl #48
	str x1, [x0, #2664]
	movz x1, #43682, lsl #0
	movk x1, #2997, lsl #16
	movk x1, #4773, lsl #32
	movk x1, #25635, lsl #48
	str x1, [x0, #2672]
	movz x1, #36519, lsl #0
	movk x1, #18206, lsl #16
	movk x1, #43956, lsl #32
	movk x1, #27210, lsl #48
	str x1, [x0, #2680]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	str x1, [x0, #2112]
	movz x5, #1, lsl #0
	orr x1, x1, x5
	movz x5, #3, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2176]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #2184]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #2192]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #2200]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #2208]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #2216]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #2224]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #2232]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x1, [x0, #2176]
	str x1, [x0, #1920]
	ldr x1, [x0, #2184]
	str x1, [x0, #1928]
	ldr x1, [x0, #2192]
	str x1, [x0, #1936]
	ldr x1, [x0, #2200]
	str x1, [x0, #1944]
	ldr x1, [x0, #2208]
	str x1, [x0, #1952]
	ldr x1, [x0, #2216]
	str x1, [x0, #1960]
	ldr x1, [x0, #2224]
	str x1, [x0, #1968]
	ldr x1, [x0, #2232]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #2560, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2240]
	ldr x1, [x0, #1928]
	str x1, [x0, #2248]
	ldr x1, [x0, #1936]
	str x1, [x0, #2256]
	ldr x1, [x0, #1944]
	str x1, [x0, #2264]
	ldr x1, [x0, #1952]
	str x1, [x0, #2272]
	ldr x1, [x0, #1960]
	str x1, [x0, #2280]
	ldr x1, [x0, #1968]
	str x1, [x0, #2288]
	ldr x1, [x0, #1976]
	str x1, [x0, #2296]
	ldr x1, [x0, #2240]
	str x1, [x0, #1920]
	ldr x1, [x0, #2248]
	str x1, [x0, #1928]
	ldr x1, [x0, #2256]
	str x1, [x0, #1936]
	ldr x1, [x0, #2264]
	str x1, [x0, #1944]
	ldr x1, [x0, #2272]
	str x1, [x0, #1952]
	ldr x1, [x0, #2280]
	str x1, [x0, #1960]
	ldr x1, [x0, #2288]
	str x1, [x0, #1968]
	ldr x1, [x0, #2296]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #2240, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2688]
	ldr x1, [x0, #1928]
	str x1, [x0, #2696]
	ldr x1, [x0, #1936]
	str x1, [x0, #2704]
	ldr x1, [x0, #1944]
	str x1, [x0, #2712]
	ldr x1, [x0, #1952]
	str x1, [x0, #2720]
	ldr x1, [x0, #1960]
	str x1, [x0, #2728]
	ldr x1, [x0, #1968]
	str x1, [x0, #2736]
	ldr x1, [x0, #1976]
	str x1, [x0, #2744]
	ldr x1, [x0, #2688]
	str x1, [x0, #1920]
	ldr x1, [x0, #2696]
	str x1, [x0, #1928]
	ldr x1, [x0, #2704]
	str x1, [x0, #1936]
	ldr x1, [x0, #2712]
	str x1, [x0, #1944]
	ldr x1, [x0, #2720]
	str x1, [x0, #1952]
	ldr x1, [x0, #2728]
	str x1, [x0, #1960]
	ldr x1, [x0, #2736]
	str x1, [x0, #1968]
	ldr x1, [x0, #2744]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #2240, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2752]
	ldr x1, [x0, #1928]
	str x1, [x0, #2760]
	ldr x1, [x0, #1936]
	str x1, [x0, #2768]
	ldr x1, [x0, #1944]
	str x1, [x0, #2776]
	ldr x1, [x0, #1952]
	str x1, [x0, #2784]
	ldr x1, [x0, #1960]
	str x1, [x0, #2792]
	ldr x1, [x0, #1968]
	str x1, [x0, #2800]
	ldr x1, [x0, #1976]
	str x1, [x0, #2808]
	ldr x1, [x0, #448]
	str x1, [x0, #1920]
	ldr x1, [x0, #456]
	str x1, [x0, #1928]
	ldr x1, [x0, #464]
	str x1, [x0, #1936]
	ldr x1, [x0, #472]
	str x1, [x0, #1944]
	ldr x1, [x0, #480]
	str x1, [x0, #1952]
	ldr x1, [x0, #488]
	str x1, [x0, #1960]
	ldr x1, [x0, #496]
	str x1, [x0, #1968]
	ldr x1, [x0, #504]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #2240, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2688]
	ldr x1, [x0, #1928]
	str x1, [x0, #2696]
	ldr x1, [x0, #1936]
	str x1, [x0, #2704]
	ldr x1, [x0, #1944]
	str x1, [x0, #2712]
	ldr x1, [x0, #1952]
	str x1, [x0, #2720]
	ldr x1, [x0, #1960]
	str x1, [x0, #2728]
	ldr x1, [x0, #1968]
	str x1, [x0, #2736]
	ldr x1, [x0, #1976]
	str x1, [x0, #2744]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2752]
	ldr x9, [x0, #2760]
	ldr x10, [x0, #2768]
	ldr x11, [x0, #2776]
	ldr x12, [x0, #2784]
	ldr x13, [x0, #2792]
	ldr x14, [x0, #2800]
	ldr x15, [x0, #2808]
	ldr x2, [x0, #2688]
	adds x8, x8, x2
	ldr x2, [x0, #2696]
	adcs x9, x9, x2
	ldr x2, [x0, #2704]
	adcs x10, x10, x2
	ldr x2, [x0, #2712]
	adcs x11, x11, x2
	ldr x2, [x0, #2720]
	adcs x12, x12, x2
	ldr x2, [x0, #2728]
	adcs x13, x13, x2
	ldr x2, [x0, #2736]
	adcs x14, x14, x2
	ldr x2, [x0, #2744]
	adcs x15, x15, x2
	adc x21, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	ldr x2, [x0, #96]
	sbcs x6, x12, x2
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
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
	str x8, [x0, #2496]
	str x9, [x0, #2504]
	str x10, [x0, #2512]
	str x11, [x0, #2520]
	str x12, [x0, #2528]
	str x13, [x0, #2536]
	str x14, [x0, #2544]
	str x15, [x0, #2552]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2496]
	ldr x9, [x0, #2504]
	ldr x10, [x0, #2512]
	ldr x11, [x0, #2520]
	ldr x12, [x0, #2528]
	ldr x13, [x0, #2536]
	ldr x14, [x0, #2544]
	ldr x15, [x0, #2552]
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
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	ldr x2, [x0, #96]
	sbcs x6, x12, x2
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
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
	str x8, [x0, #2752]
	str x9, [x0, #2760]
	str x10, [x0, #2768]
	str x11, [x0, #2776]
	str x12, [x0, #2784]
	str x13, [x0, #2792]
	str x14, [x0, #2800]
	str x15, [x0, #2808]
	ldr x1, [x0, #2752]
	str x1, [x0, #1920]
	ldr x1, [x0, #2760]
	str x1, [x0, #1928]
	ldr x1, [x0, #2768]
	str x1, [x0, #1936]
	ldr x1, [x0, #2776]
	str x1, [x0, #1944]
	ldr x1, [x0, #2784]
	str x1, [x0, #1952]
	ldr x1, [x0, #2792]
	str x1, [x0, #1960]
	ldr x1, [x0, #2800]
	str x1, [x0, #1968]
	ldr x1, [x0, #2808]
	str x1, [x0, #1976]
	ldr x1, [x0, #1920]
	str x1, [x0, #960]
	ldr x1, [x0, #1928]
	str x1, [x0, #968]
	ldr x1, [x0, #1936]
	str x1, [x0, #976]
	ldr x1, [x0, #1944]
	str x1, [x0, #984]
	ldr x1, [x0, #1952]
	str x1, [x0, #992]
	ldr x1, [x0, #1960]
	str x1, [x0, #1000]
	ldr x1, [x0, #1968]
	str x1, [x0, #1008]
	ldr x1, [x0, #1976]
	str x1, [x0, #1016]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1920, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1472]
	ldr x1, [x0, #1928]
	str x1, [x0, #1480]
	ldr x1, [x0, #1936]
	str x1, [x0, #1488]
	ldr x1, [x0, #1944]
	str x1, [x0, #1496]
	ldr x1, [x0, #1952]
	str x1, [x0, #1504]
	ldr x1, [x0, #1960]
	str x1, [x0, #1512]
	ldr x1, [x0, #1968]
	str x1, [x0, #1520]
	ldr x1, [x0, #1976]
	str x1, [x0, #1528]
	ldr x1, [x0, #2752]
	str x1, [x0, #1920]
	ldr x1, [x0, #2760]
	str x1, [x0, #1928]
	ldr x1, [x0, #2768]
	str x1, [x0, #1936]
	ldr x1, [x0, #2776]
	str x1, [x0, #1944]
	ldr x1, [x0, #2784]
	str x1, [x0, #1952]
	ldr x1, [x0, #2792]
	str x1, [x0, #1960]
	ldr x1, [x0, #2800]
	str x1, [x0, #1968]
	ldr x1, [x0, #2808]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1024]
	ldr x1, [x0, #1928]
	str x1, [x0, #1032]
	ldr x1, [x0, #1936]
	str x1, [x0, #1040]
	ldr x1, [x0, #1944]
	str x1, [x0, #1048]
	ldr x1, [x0, #1952]
	str x1, [x0, #1056]
	ldr x1, [x0, #1960]
	str x1, [x0, #1064]
	ldr x1, [x0, #1968]
	str x1, [x0, #1072]
	ldr x1, [x0, #1976]
	str x1, [x0, #1080]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1088]
	ldr x1, [x0, #1928]
	str x1, [x0, #1096]
	ldr x1, [x0, #1936]
	str x1, [x0, #1104]
	ldr x1, [x0, #1944]
	str x1, [x0, #1112]
	ldr x1, [x0, #1952]
	str x1, [x0, #1120]
	ldr x1, [x0, #1960]
	str x1, [x0, #1128]
	ldr x1, [x0, #1968]
	str x1, [x0, #1136]
	ldr x1, [x0, #1976]
	str x1, [x0, #1144]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1152]
	ldr x1, [x0, #1928]
	str x1, [x0, #1160]
	ldr x1, [x0, #1936]
	str x1, [x0, #1168]
	ldr x1, [x0, #1944]
	str x1, [x0, #1176]
	ldr x1, [x0, #1952]
	str x1, [x0, #1184]
	ldr x1, [x0, #1960]
	str x1, [x0, #1192]
	ldr x1, [x0, #1968]
	str x1, [x0, #1200]
	ldr x1, [x0, #1976]
	str x1, [x0, #1208]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1216]
	ldr x1, [x0, #1928]
	str x1, [x0, #1224]
	ldr x1, [x0, #1936]
	str x1, [x0, #1232]
	ldr x1, [x0, #1944]
	str x1, [x0, #1240]
	ldr x1, [x0, #1952]
	str x1, [x0, #1248]
	ldr x1, [x0, #1960]
	str x1, [x0, #1256]
	ldr x1, [x0, #1968]
	str x1, [x0, #1264]
	ldr x1, [x0, #1976]
	str x1, [x0, #1272]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1280]
	ldr x1, [x0, #1928]
	str x1, [x0, #1288]
	ldr x1, [x0, #1936]
	str x1, [x0, #1296]
	ldr x1, [x0, #1944]
	str x1, [x0, #1304]
	ldr x1, [x0, #1952]
	str x1, [x0, #1312]
	ldr x1, [x0, #1960]
	str x1, [x0, #1320]
	ldr x1, [x0, #1968]
	str x1, [x0, #1328]
	ldr x1, [x0, #1976]
	str x1, [x0, #1336]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1344]
	ldr x1, [x0, #1928]
	str x1, [x0, #1352]
	ldr x1, [x0, #1936]
	str x1, [x0, #1360]
	ldr x1, [x0, #1944]
	str x1, [x0, #1368]
	ldr x1, [x0, #1952]
	str x1, [x0, #1376]
	ldr x1, [x0, #1960]
	str x1, [x0, #1384]
	ldr x1, [x0, #1968]
	str x1, [x0, #1392]
	ldr x1, [x0, #1976]
	str x1, [x0, #1400]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1472, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #1408]
	ldr x1, [x0, #1928]
	str x1, [x0, #1416]
	ldr x1, [x0, #1936]
	str x1, [x0, #1424]
	ldr x1, [x0, #1944]
	str x1, [x0, #1432]
	ldr x1, [x0, #1952]
	str x1, [x0, #1440]
	ldr x1, [x0, #1960]
	str x1, [x0, #1448]
	ldr x1, [x0, #1968]
	str x1, [x0, #1456]
	ldr x1, [x0, #1976]
	str x1, [x0, #1464]
	ldr x1, [x0, #1088]
	str x1, [x0, #1920]
	ldr x1, [x0, #1096]
	str x1, [x0, #1928]
	ldr x1, [x0, #1104]
	str x1, [x0, #1936]
	ldr x1, [x0, #1112]
	str x1, [x0, #1944]
	ldr x1, [x0, #1120]
	str x1, [x0, #1952]
	ldr x1, [x0, #1128]
	str x1, [x0, #1960]
	ldr x1, [x0, #1136]
	str x1, [x0, #1968]
	ldr x1, [x0, #1144]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #12, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #13, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #11, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #11, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #10, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1344, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #10, lsl #0
	movz x2, #1088, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1280, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #1152, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1216, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1408, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #960, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #320, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2368]
	ldr x1, [x0, #1928]
	str x1, [x0, #2376]
	ldr x1, [x0, #1936]
	str x1, [x0, #2384]
	ldr x1, [x0, #1944]
	str x1, [x0, #2392]
	ldr x1, [x0, #1952]
	str x1, [x0, #2400]
	ldr x1, [x0, #1960]
	str x1, [x0, #2408]
	ldr x1, [x0, #1968]
	str x1, [x0, #2416]
	ldr x1, [x0, #1976]
	str x1, [x0, #2424]
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #2368]
	subs x8, x8, x2
	ldr x2, [x0, #2376]
	sbcs x9, x9, x2
	ldr x2, [x0, #2384]
	sbcs x10, x10, x2
	ldr x2, [x0, #2392]
	sbcs x11, x11, x2
	ldr x2, [x0, #2400]
	sbcs x12, x12, x2
	ldr x2, [x0, #2408]
	sbcs x13, x13, x2
	ldr x2, [x0, #2416]
	sbcs x14, x14, x2
	ldr x2, [x0, #2424]
	sbcs x15, x15, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #2432]
	str x9, [x0, #2440]
	str x10, [x0, #2448]
	str x11, [x0, #2456]
	str x12, [x0, #2464]
	str x13, [x0, #2472]
	str x14, [x0, #2480]
	str x15, [x0, #2488]
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2112]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2432]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2368]
	ldr x1, [x0, #2376]
	ldr x2, [x0, #2440]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2376]
	ldr x1, [x0, #2384]
	ldr x2, [x0, #2448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2384]
	ldr x1, [x0, #2392]
	ldr x2, [x0, #2456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2392]
	ldr x1, [x0, #2400]
	ldr x2, [x0, #2464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2400]
	ldr x1, [x0, #2408]
	ldr x2, [x0, #2472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2408]
	ldr x1, [x0, #2416]
	ldr x2, [x0, #2480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2416]
	ldr x1, [x0, #2424]
	ldr x2, [x0, #2488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2424]
	ldr x1, [x0, #2368]
	str x1, [x0, #1920]
	ldr x1, [x0, #2376]
	str x1, [x0, #1928]
	ldr x1, [x0, #2384]
	str x1, [x0, #1936]
	ldr x1, [x0, #2392]
	str x1, [x0, #1944]
	ldr x1, [x0, #2400]
	str x1, [x0, #1952]
	ldr x1, [x0, #2408]
	str x1, [x0, #1960]
	ldr x1, [x0, #2416]
	str x1, [x0, #1968]
	ldr x1, [x0, #2424]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #2560, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2304]
	ldr x1, [x0, #1928]
	str x1, [x0, #2312]
	ldr x1, [x0, #1936]
	str x1, [x0, #2320]
	ldr x1, [x0, #1944]
	str x1, [x0, #2328]
	ldr x1, [x0, #1952]
	str x1, [x0, #2336]
	ldr x1, [x0, #1960]
	str x1, [x0, #2344]
	ldr x1, [x0, #1968]
	str x1, [x0, #2352]
	ldr x1, [x0, #1976]
	str x1, [x0, #2360]
	ldr x1, [x0, #2304]
	str x1, [x0, #1920]
	ldr x1, [x0, #2312]
	str x1, [x0, #1928]
	ldr x1, [x0, #2320]
	str x1, [x0, #1936]
	ldr x1, [x0, #2328]
	str x1, [x0, #1944]
	ldr x1, [x0, #2336]
	str x1, [x0, #1952]
	ldr x1, [x0, #2344]
	str x1, [x0, #1960]
	ldr x1, [x0, #2352]
	str x1, [x0, #1968]
	ldr x1, [x0, #2360]
	str x1, [x0, #1976]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #2304, lsl #0
	bl {vg_brainpoolp512r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1920]
	str x1, [x0, #2688]
	ldr x1, [x0, #1928]
	str x1, [x0, #2696]
	ldr x1, [x0, #1936]
	str x1, [x0, #2704]
	ldr x1, [x0, #1944]
	str x1, [x0, #2712]
	ldr x1, [x0, #1952]
	str x1, [x0, #2720]
	ldr x1, [x0, #1960]
	str x1, [x0, #2728]
	ldr x1, [x0, #1968]
	str x1, [x0, #2736]
	ldr x1, [x0, #1976]
	str x1, [x0, #2744]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2688]
	ldr x9, [x0, #2696]
	ldr x10, [x0, #2704]
	ldr x11, [x0, #2712]
	ldr x12, [x0, #2720]
	ldr x13, [x0, #2728]
	ldr x14, [x0, #2736]
	ldr x15, [x0, #2744]
	ldr x2, [x0, #2752]
	subs x8, x8, x2
	ldr x2, [x0, #2760]
	sbcs x9, x9, x2
	ldr x2, [x0, #2768]
	sbcs x10, x10, x2
	ldr x2, [x0, #2776]
	sbcs x11, x11, x2
	ldr x2, [x0, #2784]
	sbcs x12, x12, x2
	ldr x2, [x0, #2792]
	sbcs x13, x13, x2
	ldr x2, [x0, #2800]
	sbcs x14, x14, x2
	ldr x2, [x0, #2808]
	sbcs x15, x15, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #2496]
	str x9, [x0, #2504]
	str x10, [x0, #2512]
	str x11, [x0, #2520]
	str x12, [x0, #2528]
	str x13, [x0, #2536]
	str x14, [x0, #2544]
	str x15, [x0, #2552]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2496]
	ldr x2, [x0, #2504]
	orr x1, x1, x2
	ldr x2, [x0, #2512]
	orr x1, x1, x2
	ldr x2, [x0, #2520]
	orr x1, x1, x2
	ldr x2, [x0, #2528]
	orr x1, x1, x2
	ldr x2, [x0, #2536]
	orr x1, x1, x2
	ldr x2, [x0, #2544]
	orr x1, x1, x2
	ldr x2, [x0, #2552]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2112]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	movz x7, #0, lsl #0
	add x2, x3, #1
	sub x2, x7, x2
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x3, [x0, #2880]
	movz x1, #4, lsl #0
	and x1, x1, x3
	strb w1, [x20, #0]
	add x6, x20, #1
	ldr x1, [x0, #2176]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #56]
	ldr x1, [x0, #2184]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #48]
	ldr x1, [x0, #2192]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #40]
	ldr x1, [x0, #2200]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #32]
	ldr x1, [x0, #2208]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #24]
	ldr x1, [x0, #2216]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #16]
	ldr x1, [x0, #2224]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #8]
	ldr x1, [x0, #2232]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #0]
	ldr x1, [x0, #2368]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #120]
	ldr x1, [x0, #2376]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #112]
	ldr x1, [x0, #2384]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #104]
	ldr x1, [x0, #2392]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #96]
	ldr x1, [x0, #2400]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #88]
	ldr x1, [x0, #2408]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #80]
	ldr x1, [x0, #2416]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #72]
	ldr x1, [x0, #2424]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #64]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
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
	movi v29.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6
