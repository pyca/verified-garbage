// The functions of `src/internal/vg_inv4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #2560]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #10, lsl #0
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
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2272]
	ldr x3, [x0, #2312]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	movz x12, #0, lsl #0
	add x2, x0, #2272
	add x3, x0, #2312
	add x8, x0, #2512
	movz x9, #5, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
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
	movz x9, #5, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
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
	movz x9, #5, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
	umov x30, v31.d[0]
	ldr x2, [x0, #2512]
	ldr x17, [x0, #2664]
	mul x16, x2, x17
	ldr x3, [x0, #2544]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #2552]
	movz x10, #0, lsl #0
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
	movz x9, #5, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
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
	movz x10, #0, lsl #0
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
	movz x12, #0, lsl #0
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
	movz x7, #0, lsl #0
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
	movz x12, #0, lsl #0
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
