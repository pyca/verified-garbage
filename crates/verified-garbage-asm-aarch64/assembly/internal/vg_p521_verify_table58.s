// The functions of `src/internal/vg_p521_verify_table58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_verify_table58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	ldr x1, [x0, #2800]
	str x1, [x0, #5248]
	ldr x1, [x0, #2808]
	str x1, [x0, #5256]
	ldr x1, [x0, #2816]
	str x1, [x0, #5264]
	ldr x1, [x0, #2824]
	str x1, [x0, #5272]
	ldr x1, [x0, #2832]
	str x1, [x0, #5280]
	ldr x1, [x0, #2840]
	str x1, [x0, #5288]
	ldr x1, [x0, #2848]
	str x1, [x0, #5296]
	ldr x1, [x0, #2856]
	str x1, [x0, #5304]
	ldr x1, [x0, #2864]
	str x1, [x0, #5312]
	ldr x1, [x0, #3160]
	str x1, [x0, #5320]
	ldr x1, [x0, #3168]
	str x1, [x0, #5328]
	ldr x1, [x0, #3176]
	str x1, [x0, #5336]
	ldr x1, [x0, #3184]
	str x1, [x0, #5344]
	ldr x1, [x0, #3192]
	str x1, [x0, #5352]
	ldr x1, [x0, #3200]
	str x1, [x0, #5360]
	ldr x1, [x0, #3208]
	str x1, [x0, #5368]
	ldr x1, [x0, #3216]
	str x1, [x0, #5376]
	ldr x1, [x0, #3224]
	str x1, [x0, #5384]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	mov v30.d[1], x20
	movz x16, #8, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tfwd58}
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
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
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	ldr x1, [x0, #64]
	str x1, [x0, #5728]
	ldr x1, [x0, #72]
	str x1, [x0, #5736]
	ldr x1, [x0, #80]
	str x1, [x0, #5744]
	ldr x1, [x0, #88]
	str x1, [x0, #5752]
	ldr x1, [x0, #96]
	str x1, [x0, #5760]
	ldr x1, [x0, #104]
	str x1, [x0, #5768]
	ldr x1, [x0, #112]
	str x1, [x0, #5776]
	ldr x1, [x0, #120]
	str x1, [x0, #5784]
	ldr x1, [x0, #128]
	str x1, [x0, #5792]
	ldr x1, [x0, #1216]
	str x1, [x0, #5800]
	ldr x1, [x0, #1224]
	str x1, [x0, #5808]
	ldr x1, [x0, #1232]
	str x1, [x0, #5816]
	ldr x1, [x0, #1240]
	str x1, [x0, #5824]
	ldr x1, [x0, #1248]
	str x1, [x0, #5832]
	ldr x1, [x0, #1256]
	str x1, [x0, #5840]
	ldr x1, [x0, #1264]
	str x1, [x0, #5848]
	ldr x1, [x0, #1272]
	str x1, [x0, #5856]
	ldr x1, [x0, #1280]
	str x1, [x0, #5864]
	movz x1, #0, lsl #48
	str x1, [x0, #5872]
	str x1, [x0, #5880]
	str x1, [x0, #5888]
	movz x1, #128, lsl #16
	str x1, [x0, #5896]
	movz x1, #0, lsl #48
	str x1, [x0, #5904]
	str x1, [x0, #5912]
	str x1, [x0, #5920]
	str x1, [x0, #5928]
	str x1, [x0, #5936]
	movz x1, #1, lsl #0
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	ldr x1, [x0, #2152]
	str x1, [x0, #5248]
	ldr x1, [x0, #2160]
	str x1, [x0, #5256]
	ldr x1, [x0, #2168]
	str x1, [x0, #5264]
	ldr x1, [x0, #2176]
	str x1, [x0, #5272]
	ldr x1, [x0, #2184]
	str x1, [x0, #5280]
	ldr x1, [x0, #2192]
	str x1, [x0, #5288]
	ldr x1, [x0, #2200]
	str x1, [x0, #5296]
	ldr x1, [x0, #2208]
	str x1, [x0, #5304]
	ldr x1, [x0, #2216]
	str x1, [x0, #5312]
	ldr x5, [x0, #2512]
	ldr x6, [x0, #2520]
	ldr x7, [x0, #2528]
	ldr x8, [x0, #2536]
	ldr x9, [x0, #2544]
	ldr x10, [x0, #2552]
	ldr x11, [x0, #2560]
	ldr x12, [x0, #2568]
	ldr x13, [x0, #2576]
	movz x14, #0, lsl #0
	movz x15, #511, lsl #0
	movz x21, #256, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #1072
20:
	and x1, x5, x23
	cbnz x1, 21f
	movz x2, #0, lsl #0
	b 22f
21:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
22:
	strb w2, [x20, #0]
	lsr x3, x2, #8
	strb w3, [x20, #1]
	add x20, x20, #2
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 20b
	ldr x5, [x0, #2584]
	ldr x6, [x0, #2592]
	ldr x7, [x0, #2600]
	ldr x8, [x0, #2608]
	ldr x9, [x0, #2616]
	ldr x10, [x0, #2624]
	ldr x11, [x0, #2632]
	ldr x12, [x0, #2640]
	ldr x13, [x0, #2648]
	movz x14, #0, lsl #0
	movz x15, #31, lsl #0
	movz x21, #16, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #3304
23:
	and x1, x5, x23
	cbnz x1, 24f
	movz x2, #0, lsl #0
	b 25f
24:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
25:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 23b
	umov x30, v25.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
