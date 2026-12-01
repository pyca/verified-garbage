// The functions of `src/internal/vg_brainpoolp512r1_check_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_check_point:
	mov v24.d[0], x21
	mov v24.d[1], x22
	mov v25.d[0], x23
	mov v25.d[1], x24
	mov v26.d[0], x25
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
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #2376]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #2384]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #2392]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #2400]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #2408]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #2416]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #2424]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2240
	add x25, x0, #2176
	add x24, x0, #2560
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
	add x25, x0, #2368
	add x24, x0, #2560
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2432
	add x25, x0, #2304
	add x24, x0, #2304
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #2688
	add x25, x0, #2240
	add x24, x0, #2240
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #2752
	add x25, x0, #2688
	add x24, x0, #2240
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #2688
	add x25, x0, #448
	add x24, x0, #2240
	bl {vg_brainpoolp512r1_prod}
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
	movz x7, #0, lsl #0
	ldr x8, [x0, #2432]
	ldr x9, [x0, #2440]
	ldr x10, [x0, #2448]
	ldr x11, [x0, #2456]
	ldr x12, [x0, #2464]
	ldr x13, [x0, #2472]
	ldr x14, [x0, #2480]
	ldr x15, [x0, #2488]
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
	str x8, [x0, #2688]
	str x9, [x0, #2696]
	str x10, [x0, #2704]
	str x11, [x0, #2712]
	str x12, [x0, #2720]
	str x13, [x0, #2728]
	str x14, [x0, #2736]
	str x15, [x0, #2744]
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2688]
	ldr x2, [x0, #2696]
	orr x1, x1, x2
	ldr x2, [x0, #2704]
	orr x1, x1, x2
	ldr x2, [x0, #2712]
	orr x1, x1, x2
	ldr x2, [x0, #2720]
	orr x1, x1, x2
	ldr x2, [x0, #2728]
	orr x1, x1, x2
	ldr x2, [x0, #2736]
	orr x1, x1, x2
	ldr x2, [x0, #2744]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x3, [x0, #2880]
	ldr x1, [x0, #576]
	ldr x2, [x0, #2240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2496]
	ldr x1, [x0, #584]
	ldr x2, [x0, #2248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2504]
	ldr x1, [x0, #592]
	ldr x2, [x0, #2256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2512]
	ldr x1, [x0, #600]
	ldr x2, [x0, #2264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2520]
	ldr x1, [x0, #608]
	ldr x2, [x0, #2272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2528]
	ldr x1, [x0, #616]
	ldr x2, [x0, #2280]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2536]
	ldr x1, [x0, #624]
	ldr x2, [x0, #2288]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2544]
	ldr x1, [x0, #632]
	ldr x2, [x0, #2296]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2552]
	ldr x1, [x0, #640]
	ldr x2, [x0, #2304]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2816]
	ldr x1, [x0, #648]
	ldr x2, [x0, #2312]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2824]
	ldr x1, [x0, #656]
	ldr x2, [x0, #2320]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2832]
	ldr x1, [x0, #664]
	ldr x2, [x0, #2328]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2840]
	ldr x1, [x0, #672]
	ldr x2, [x0, #2336]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2848]
	ldr x1, [x0, #680]
	ldr x2, [x0, #2344]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2856]
	ldr x1, [x0, #688]
	ldr x2, [x0, #2352]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2864]
	ldr x1, [x0, #696]
	ldr x2, [x0, #2360]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2872]
	umov x21, v24.d[0]
	umov x22, v24.d[1]
	umov x23, v25.d[0]
	umov x24, v25.d[1]
	umov x25, v26.d[0]
	ret
	.p2align 6
