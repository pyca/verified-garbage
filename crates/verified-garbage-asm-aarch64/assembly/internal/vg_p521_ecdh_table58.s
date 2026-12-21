// The functions of `src/internal/vg_p521_ecdh_table58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_ecdh_table58:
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
	str x26, [x0, #5328]
	str x27, [x0, #5336]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tfwd58}
	umov x20, v30.d[1]
	ldr x26, [x0, #5328]
	ldr x27, [x0, #5336]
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
	umov x30, v25.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
