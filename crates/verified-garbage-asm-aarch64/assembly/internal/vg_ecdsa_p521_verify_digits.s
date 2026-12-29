// The functions of `src/internal/vg_ecdsa_p521_verify_digits.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_verify_digits:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v23.2d, x30
	add x16, x0, x19
	add x16, x16, x19
	ldrb w2, [x16, #1001]
	lsr x2, x2, #1
	cbnz x2, 20f
	b 21f
20:
	add x0, x0, #2112
	str x26, [x0, #3672]
	str x27, [x0, #3680]
	mov v30.d[1], x20
	lsr x3, x2, #6
	movz x4, #0, lsl #0
	sub x4, x4, x3
	lsr x2, x2, #1
	eor x2, x2, x4
	movz x4, #63, lsl #0
	and x2, x2, x4
	movz x16, #144, lsl #0
	mul x17, x2, x16
	add x17, x17, x0
	add x17, x17, #2520
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #1152
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #1224
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1440
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3672]
	ldr x27, [x0, #3680]
	sub x0, x0, #2112
	ldr x8, [x0, #3408]
	ldr x9, [x0, #3416]
	ldr x10, [x0, #3424]
	ldr x11, [x0, #3432]
	ldr x12, [x0, #3440]
	ldr x13, [x0, #3448]
	ldr x14, [x0, #3456]
	ldr x15, [x0, #3464]
	ldr x21, [x0, #3472]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3480]
	adds x8, x8, x2
	ldr x2, [x0, #3488]
	adcs x9, x9, x2
	ldr x2, [x0, #3496]
	adcs x10, x10, x2
	ldr x2, [x0, #3504]
	adcs x11, x11, x2
	ldr x2, [x0, #3512]
	adcs x12, x12, x2
	ldr x2, [x0, #3520]
	adcs x13, x13, x2
	ldr x2, [x0, #3528]
	adcs x14, x14, x2
	ldr x2, [x0, #3536]
	adcs x15, x15, x2
	ldr x2, [x0, #3544]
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
	str x8, [x0, #2584]
	str x9, [x0, #2592]
	str x10, [x0, #2600]
	str x11, [x0, #2608]
	str x12, [x0, #2616]
	str x13, [x0, #2624]
	str x14, [x0, #2632]
	str x15, [x0, #2640]
	str x21, [x0, #2648]
	ldr x8, [x0, #3552]
	ldr x9, [x0, #3560]
	ldr x10, [x0, #3568]
	ldr x11, [x0, #3576]
	ldr x12, [x0, #3584]
	ldr x13, [x0, #3592]
	ldr x14, [x0, #3600]
	ldr x15, [x0, #3608]
	ldr x21, [x0, #3616]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3624]
	adds x8, x8, x2
	ldr x2, [x0, #3632]
	adcs x9, x9, x2
	ldr x2, [x0, #3640]
	adcs x10, x10, x2
	ldr x2, [x0, #3648]
	adcs x11, x11, x2
	ldr x2, [x0, #3656]
	adcs x12, x12, x2
	ldr x2, [x0, #3664]
	adcs x13, x13, x2
	ldr x2, [x0, #3672]
	adcs x14, x14, x2
	ldr x2, [x0, #3680]
	adcs x15, x15, x2
	ldr x2, [x0, #3688]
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
	str x8, [x0, #2656]
	str x9, [x0, #2664]
	str x10, [x0, #2672]
	str x11, [x0, #2680]
	str x12, [x0, #2688]
	str x13, [x0, #2696]
	str x14, [x0, #2704]
	str x15, [x0, #2712]
	str x21, [x0, #2720]
	add x16, x0, x19
	add x16, x16, x19
	ldrb w2, [x16, #1001]
	lsr x3, x2, #7
	cbnz x3, 22f
	b 23f
22:
	movz x7, #0, lsl #0
	ldr x8, [x0, #280]
	ldr x9, [x0, #288]
	ldr x10, [x0, #296]
	ldr x11, [x0, #304]
	ldr x12, [x0, #312]
	ldr x13, [x0, #320]
	ldr x14, [x0, #328]
	ldr x15, [x0, #336]
	ldr x21, [x0, #344]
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
	ldr x2, [x0, #128]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2656]
	str x9, [x0, #2664]
	str x10, [x0, #2672]
	str x11, [x0, #2680]
	str x12, [x0, #2688]
	str x13, [x0, #2696]
	str x14, [x0, #2704]
	str x15, [x0, #2712]
	str x21, [x0, #2720]
23:
	ldr x1, [x0, #424]
	str x1, [x0, #2728]
	ldr x1, [x0, #432]
	str x1, [x0, #2736]
	ldr x1, [x0, #440]
	str x1, [x0, #2744]
	ldr x1, [x0, #448]
	str x1, [x0, #2752]
	ldr x1, [x0, #456]
	str x1, [x0, #2760]
	ldr x1, [x0, #464]
	str x1, [x0, #2768]
	ldr x1, [x0, #472]
	str x1, [x0, #2776]
	ldr x1, [x0, #480]
	str x1, [x0, #2784]
	ldr x1, [x0, #488]
	str x1, [x0, #2792]
	ldr x1, [x0, #2152]
	str x1, [x0, #2368]
	ldr x1, [x0, #2160]
	str x1, [x0, #2376]
	ldr x1, [x0, #2168]
	str x1, [x0, #2384]
	ldr x1, [x0, #2176]
	str x1, [x0, #2392]
	ldr x1, [x0, #2184]
	str x1, [x0, #2400]
	ldr x1, [x0, #2192]
	str x1, [x0, #2408]
	ldr x1, [x0, #2200]
	str x1, [x0, #2416]
	ldr x1, [x0, #2208]
	str x1, [x0, #2424]
	ldr x1, [x0, #2216]
	str x1, [x0, #2432]
	ldr x1, [x0, #2224]
	str x1, [x0, #2440]
	ldr x1, [x0, #2232]
	str x1, [x0, #2448]
	ldr x1, [x0, #2240]
	str x1, [x0, #2456]
	ldr x1, [x0, #2248]
	str x1, [x0, #2464]
	ldr x1, [x0, #2256]
	str x1, [x0, #2472]
	ldr x1, [x0, #2264]
	str x1, [x0, #2480]
	ldr x1, [x0, #2272]
	str x1, [x0, #2488]
	ldr x1, [x0, #2280]
	str x1, [x0, #2496]
	ldr x1, [x0, #2288]
	str x1, [x0, #2504]
	ldr x1, [x0, #2296]
	str x1, [x0, #2512]
	ldr x1, [x0, #2304]
	str x1, [x0, #2520]
	ldr x1, [x0, #2312]
	str x1, [x0, #2528]
	ldr x1, [x0, #2320]
	str x1, [x0, #2536]
	ldr x1, [x0, #2328]
	str x1, [x0, #2544]
	ldr x1, [x0, #2336]
	str x1, [x0, #2552]
	ldr x1, [x0, #2344]
	str x1, [x0, #2560]
	ldr x1, [x0, #2352]
	str x1, [x0, #2568]
	ldr x1, [x0, #2360]
	str x1, [x0, #2576]
	ldr x1, [x0, #424]
	str x1, [x0, #2224]
	ldr x1, [x0, #432]
	str x1, [x0, #2232]
	ldr x1, [x0, #440]
	str x1, [x0, #2240]
	ldr x1, [x0, #448]
	str x1, [x0, #2248]
	ldr x1, [x0, #456]
	str x1, [x0, #2256]
	ldr x1, [x0, #464]
	str x1, [x0, #2264]
	ldr x1, [x0, #472]
	str x1, [x0, #2272]
	ldr x1, [x0, #480]
	str x1, [x0, #2280]
	ldr x1, [x0, #488]
	str x1, [x0, #2288]
	ldr x1, [x0, #424]
	str x1, [x0, #2296]
	ldr x1, [x0, #432]
	str x1, [x0, #2304]
	ldr x1, [x0, #440]
	str x1, [x0, #2312]
	ldr x1, [x0, #448]
	str x1, [x0, #2320]
	ldr x1, [x0, #456]
	str x1, [x0, #2328]
	ldr x1, [x0, #464]
	str x1, [x0, #2336]
	ldr x1, [x0, #472]
	str x1, [x0, #2344]
	ldr x1, [x0, #480]
	str x1, [x0, #2352]
	ldr x1, [x0, #488]
	str x1, [x0, #2360]
	mov v22.d[1], x30
	bl {vg_p521_window_add}
	umov x30, v22.d[1]
21:
	add x16, x0, x19
	add x16, x16, x19
	ldrb w2, [x16, #1000]
	cbnz x2, 24f
	b 25f
24:
	add x5, x2, #0
	add x16, x0, x19
	add x16, x16, x19
	ldrb w2, [x16, #1001]
	movz x3, #1, lsl #0
	and x3, x3, x2
	add x2, x5, #0
	movz x4, #0, lsl #0
	sub x4, x4, x3
	lsr x2, x2, #1
	eor x2, x2, x4
	movz x4, #127, lsl #0
	and x2, x2, x4
	movz x3, #144, lsl #0
	mul x2, x2, x3
	adrp x16, {VG_P521_GTAB}
	add x16, x16, {VG_P521_GTAB}
	add x16, x16, x2
	ldr x4, [x16, #0]
	str x4, [x0, #2584]
	ldr x4, [x16, #8]
	str x4, [x0, #2592]
	ldr x4, [x16, #16]
	str x4, [x0, #2600]
	ldr x4, [x16, #24]
	str x4, [x0, #2608]
	ldr x4, [x16, #32]
	str x4, [x0, #2616]
	ldr x4, [x16, #40]
	str x4, [x0, #2624]
	ldr x4, [x16, #48]
	str x4, [x0, #2632]
	ldr x4, [x16, #56]
	str x4, [x0, #2640]
	ldr x4, [x16, #64]
	str x4, [x0, #2648]
	ldr x4, [x16, #72]
	str x4, [x0, #2656]
	ldr x4, [x16, #80]
	str x4, [x0, #2664]
	ldr x4, [x16, #88]
	str x4, [x0, #2672]
	ldr x4, [x16, #96]
	str x4, [x0, #2680]
	ldr x4, [x16, #104]
	str x4, [x0, #2688]
	ldr x4, [x16, #112]
	str x4, [x0, #2696]
	ldr x4, [x16, #120]
	str x4, [x0, #2704]
	ldr x4, [x16, #128]
	str x4, [x0, #2712]
	ldr x4, [x16, #136]
	str x4, [x0, #2720]
	add x16, x0, x19
	add x16, x16, x19
	ldrb w2, [x16, #1001]
	movz x3, #1, lsl #0
	and x3, x3, x2
	cbnz x3, 26f
	b 27f
26:
	movz x7, #0, lsl #0
	ldr x8, [x0, #280]
	ldr x9, [x0, #288]
	ldr x10, [x0, #296]
	ldr x11, [x0, #304]
	ldr x12, [x0, #312]
	ldr x13, [x0, #320]
	ldr x14, [x0, #328]
	ldr x15, [x0, #336]
	ldr x21, [x0, #344]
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
	ldr x2, [x0, #128]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2656]
	str x9, [x0, #2664]
	str x10, [x0, #2672]
	str x11, [x0, #2680]
	str x12, [x0, #2688]
	str x13, [x0, #2696]
	str x14, [x0, #2704]
	str x15, [x0, #2712]
	str x21, [x0, #2720]
27:
	ldr x1, [x0, #424]
	str x1, [x0, #2728]
	ldr x1, [x0, #432]
	str x1, [x0, #2736]
	ldr x1, [x0, #440]
	str x1, [x0, #2744]
	ldr x1, [x0, #448]
	str x1, [x0, #2752]
	ldr x1, [x0, #456]
	str x1, [x0, #2760]
	ldr x1, [x0, #464]
	str x1, [x0, #2768]
	ldr x1, [x0, #472]
	str x1, [x0, #2776]
	ldr x1, [x0, #480]
	str x1, [x0, #2784]
	ldr x1, [x0, #488]
	str x1, [x0, #2792]
	ldr x1, [x0, #2152]
	str x1, [x0, #2368]
	ldr x1, [x0, #2160]
	str x1, [x0, #2376]
	ldr x1, [x0, #2168]
	str x1, [x0, #2384]
	ldr x1, [x0, #2176]
	str x1, [x0, #2392]
	ldr x1, [x0, #2184]
	str x1, [x0, #2400]
	ldr x1, [x0, #2192]
	str x1, [x0, #2408]
	ldr x1, [x0, #2200]
	str x1, [x0, #2416]
	ldr x1, [x0, #2208]
	str x1, [x0, #2424]
	ldr x1, [x0, #2216]
	str x1, [x0, #2432]
	ldr x1, [x0, #2224]
	str x1, [x0, #2440]
	ldr x1, [x0, #2232]
	str x1, [x0, #2448]
	ldr x1, [x0, #2240]
	str x1, [x0, #2456]
	ldr x1, [x0, #2248]
	str x1, [x0, #2464]
	ldr x1, [x0, #2256]
	str x1, [x0, #2472]
	ldr x1, [x0, #2264]
	str x1, [x0, #2480]
	ldr x1, [x0, #2272]
	str x1, [x0, #2488]
	ldr x1, [x0, #2280]
	str x1, [x0, #2496]
	ldr x1, [x0, #2288]
	str x1, [x0, #2504]
	ldr x1, [x0, #2296]
	str x1, [x0, #2512]
	ldr x1, [x0, #2304]
	str x1, [x0, #2520]
	ldr x1, [x0, #2312]
	str x1, [x0, #2528]
	ldr x1, [x0, #2320]
	str x1, [x0, #2536]
	ldr x1, [x0, #2328]
	str x1, [x0, #2544]
	ldr x1, [x0, #2336]
	str x1, [x0, #2552]
	ldr x1, [x0, #2344]
	str x1, [x0, #2560]
	ldr x1, [x0, #2352]
	str x1, [x0, #2568]
	ldr x1, [x0, #2360]
	str x1, [x0, #2576]
	ldr x1, [x0, #424]
	str x1, [x0, #2224]
	ldr x1, [x0, #432]
	str x1, [x0, #2232]
	ldr x1, [x0, #440]
	str x1, [x0, #2240]
	ldr x1, [x0, #448]
	str x1, [x0, #2248]
	ldr x1, [x0, #456]
	str x1, [x0, #2256]
	ldr x1, [x0, #464]
	str x1, [x0, #2264]
	ldr x1, [x0, #472]
	str x1, [x0, #2272]
	ldr x1, [x0, #480]
	str x1, [x0, #2280]
	ldr x1, [x0, #488]
	str x1, [x0, #2288]
	ldr x1, [x0, #424]
	str x1, [x0, #2296]
	ldr x1, [x0, #432]
	str x1, [x0, #2304]
	ldr x1, [x0, #440]
	str x1, [x0, #2312]
	ldr x1, [x0, #448]
	str x1, [x0, #2320]
	ldr x1, [x0, #456]
	str x1, [x0, #2328]
	ldr x1, [x0, #464]
	str x1, [x0, #2336]
	ldr x1, [x0, #472]
	str x1, [x0, #2344]
	ldr x1, [x0, #480]
	str x1, [x0, #2352]
	ldr x1, [x0, #488]
	str x1, [x0, #2360]
	mov v22.d[1], x30
	bl {vg_p521_window_add}
	umov x30, v22.d[1]
25:
	umov x30, v23.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
