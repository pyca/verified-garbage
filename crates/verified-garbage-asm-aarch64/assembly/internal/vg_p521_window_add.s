// The functions of `src/internal/vg_p521_window_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_window_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2512]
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
	ldr x2, [x0, #2560]
	orr x1, x1, x2
	ldr x2, [x0, #2568]
	orr x1, x1, x2
	ldr x2, [x0, #2576]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 20f
	movz x7, #0, lsl #0
	ldr x1, [x0, #2728]
	ldr x2, [x0, #2736]
	orr x1, x1, x2
	ldr x2, [x0, #2744]
	orr x1, x1, x2
	ldr x2, [x0, #2752]
	orr x1, x1, x2
	ldr x2, [x0, #2760]
	orr x1, x1, x2
	ldr x2, [x0, #2768]
	orr x1, x1, x2
	ldr x2, [x0, #2776]
	orr x1, x1, x2
	ldr x2, [x0, #2784]
	orr x1, x1, x2
	ldr x2, [x0, #2792]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 22f
	mov v28.d[0], x30
	mov v29.d[0], x30
	movz x1, #2800, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #2224, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2584, lsl #0
	movz x3, #2800, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #2440, lsl #0
	movz x3, #2296, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3160, lsl #0
	movz x2, #2656, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3160, lsl #0
	movz x2, #3160, lsl #0
	movz x3, #2800, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #3016
	add x3, x0, #3016
	add x4, x0, #2944
	bl {vg_p521_sub_mod_p}
	add x5, x0, #3160
	add x3, x0, #3160
	add x4, x0, #3088
	bl {vg_p521_sub_mod_p}
	umov x30, v28.d[0]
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
	cbnz x2, 24f
	mov v28.d[0], x30
	mov v29.d[0], x30
	movz x1, #2800, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #3016, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #3016, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2944, lsl #0
	movz x3, #2800, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2152, lsl #0
	movz x2, #3160, lsl #0
	movz x3, #3160, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2152
	add x3, x0, #2152
	add x4, x0, #2872
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2152
	add x3, x0, #2152
	add x4, x0, #2944
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2152
	add x3, x0, #2152
	add x4, x0, #2944
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2224
	add x3, x0, #2944
	add x4, x0, #2152
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2224, lsl #0
	movz x2, #3160, lsl #0
	movz x3, #2224, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #3088, lsl #0
	movz x3, #2872, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2224
	add x3, x0, #2224
	add x4, x0, #3088
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2296, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #2728, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2296, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #3016, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	umov x30, v28.d[0]
	b 25f
24:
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
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 26f
	str xzr, [x0, #2152]
	str xzr, [x0, #2160]
	str xzr, [x0, #2168]
	str xzr, [x0, #2176]
	str xzr, [x0, #2184]
	str xzr, [x0, #2192]
	str xzr, [x0, #2200]
	str xzr, [x0, #2208]
	str xzr, [x0, #2216]
	movz x1, #128, lsl #48
	str x1, [x0, #2224]
	str xzr, [x0, #2232]
	str xzr, [x0, #2240]
	str xzr, [x0, #2248]
	str xzr, [x0, #2256]
	str xzr, [x0, #2264]
	str xzr, [x0, #2272]
	str xzr, [x0, #2280]
	str xzr, [x0, #2288]
	str xzr, [x0, #2296]
	str xzr, [x0, #2304]
	str xzr, [x0, #2312]
	str xzr, [x0, #2320]
	str xzr, [x0, #2328]
	str xzr, [x0, #2336]
	str xzr, [x0, #2344]
	str xzr, [x0, #2352]
	str xzr, [x0, #2360]
	b 27f
26:
	ldr x1, [x0, #2368]
	str x1, [x0, #2152]
	ldr x1, [x0, #2376]
	str x1, [x0, #2160]
	ldr x1, [x0, #2384]
	str x1, [x0, #2168]
	ldr x1, [x0, #2392]
	str x1, [x0, #2176]
	ldr x1, [x0, #2400]
	str x1, [x0, #2184]
	ldr x1, [x0, #2408]
	str x1, [x0, #2192]
	ldr x1, [x0, #2416]
	str x1, [x0, #2200]
	ldr x1, [x0, #2424]
	str x1, [x0, #2208]
	ldr x1, [x0, #2432]
	str x1, [x0, #2216]
	ldr x1, [x0, #2440]
	str x1, [x0, #2224]
	ldr x1, [x0, #2448]
	str x1, [x0, #2232]
	ldr x1, [x0, #2456]
	str x1, [x0, #2240]
	ldr x1, [x0, #2464]
	str x1, [x0, #2248]
	ldr x1, [x0, #2472]
	str x1, [x0, #2256]
	ldr x1, [x0, #2480]
	str x1, [x0, #2264]
	ldr x1, [x0, #2488]
	str x1, [x0, #2272]
	ldr x1, [x0, #2496]
	str x1, [x0, #2280]
	ldr x1, [x0, #2504]
	str x1, [x0, #2288]
	ldr x1, [x0, #2512]
	str x1, [x0, #2296]
	ldr x1, [x0, #2520]
	str x1, [x0, #2304]
	ldr x1, [x0, #2528]
	str x1, [x0, #2312]
	ldr x1, [x0, #2536]
	str x1, [x0, #2320]
	ldr x1, [x0, #2544]
	str x1, [x0, #2328]
	ldr x1, [x0, #2552]
	str x1, [x0, #2336]
	ldr x1, [x0, #2560]
	str x1, [x0, #2344]
	ldr x1, [x0, #2568]
	str x1, [x0, #2352]
	ldr x1, [x0, #2576]
	str x1, [x0, #2360]
	mov v31.d[1], x30
	bl {vg_p521_window_double}
	umov x30, v31.d[1]
27:
25:
	b 23f
22:
	ldr x1, [x0, #2368]
	str x1, [x0, #2152]
	ldr x1, [x0, #2376]
	str x1, [x0, #2160]
	ldr x1, [x0, #2384]
	str x1, [x0, #2168]
	ldr x1, [x0, #2392]
	str x1, [x0, #2176]
	ldr x1, [x0, #2400]
	str x1, [x0, #2184]
	ldr x1, [x0, #2408]
	str x1, [x0, #2192]
	ldr x1, [x0, #2416]
	str x1, [x0, #2200]
	ldr x1, [x0, #2424]
	str x1, [x0, #2208]
	ldr x1, [x0, #2432]
	str x1, [x0, #2216]
	ldr x1, [x0, #2440]
	str x1, [x0, #2224]
	ldr x1, [x0, #2448]
	str x1, [x0, #2232]
	ldr x1, [x0, #2456]
	str x1, [x0, #2240]
	ldr x1, [x0, #2464]
	str x1, [x0, #2248]
	ldr x1, [x0, #2472]
	str x1, [x0, #2256]
	ldr x1, [x0, #2480]
	str x1, [x0, #2264]
	ldr x1, [x0, #2488]
	str x1, [x0, #2272]
	ldr x1, [x0, #2496]
	str x1, [x0, #2280]
	ldr x1, [x0, #2504]
	str x1, [x0, #2288]
	ldr x1, [x0, #2512]
	str x1, [x0, #2296]
	ldr x1, [x0, #2520]
	str x1, [x0, #2304]
	ldr x1, [x0, #2528]
	str x1, [x0, #2312]
	ldr x1, [x0, #2536]
	str x1, [x0, #2320]
	ldr x1, [x0, #2544]
	str x1, [x0, #2328]
	ldr x1, [x0, #2552]
	str x1, [x0, #2336]
	ldr x1, [x0, #2560]
	str x1, [x0, #2344]
	ldr x1, [x0, #2568]
	str x1, [x0, #2352]
	ldr x1, [x0, #2576]
	str x1, [x0, #2360]
23:
	b 21f
20:
	ldr x1, [x0, #2584]
	str x1, [x0, #2152]
	ldr x1, [x0, #2592]
	str x1, [x0, #2160]
	ldr x1, [x0, #2600]
	str x1, [x0, #2168]
	ldr x1, [x0, #2608]
	str x1, [x0, #2176]
	ldr x1, [x0, #2616]
	str x1, [x0, #2184]
	ldr x1, [x0, #2624]
	str x1, [x0, #2192]
	ldr x1, [x0, #2632]
	str x1, [x0, #2200]
	ldr x1, [x0, #2640]
	str x1, [x0, #2208]
	ldr x1, [x0, #2648]
	str x1, [x0, #2216]
	ldr x1, [x0, #2656]
	str x1, [x0, #2224]
	ldr x1, [x0, #2664]
	str x1, [x0, #2232]
	ldr x1, [x0, #2672]
	str x1, [x0, #2240]
	ldr x1, [x0, #2680]
	str x1, [x0, #2248]
	ldr x1, [x0, #2688]
	str x1, [x0, #2256]
	ldr x1, [x0, #2696]
	str x1, [x0, #2264]
	ldr x1, [x0, #2704]
	str x1, [x0, #2272]
	ldr x1, [x0, #2712]
	str x1, [x0, #2280]
	ldr x1, [x0, #2720]
	str x1, [x0, #2288]
	ldr x1, [x0, #2728]
	str x1, [x0, #2296]
	ldr x1, [x0, #2736]
	str x1, [x0, #2304]
	ldr x1, [x0, #2744]
	str x1, [x0, #2312]
	ldr x1, [x0, #2752]
	str x1, [x0, #2320]
	ldr x1, [x0, #2760]
	str x1, [x0, #2328]
	ldr x1, [x0, #2768]
	str x1, [x0, #2336]
	ldr x1, [x0, #2776]
	str x1, [x0, #2344]
	ldr x1, [x0, #2784]
	str x1, [x0, #2352]
	ldr x1, [x0, #2792]
	str x1, [x0, #2360]
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
