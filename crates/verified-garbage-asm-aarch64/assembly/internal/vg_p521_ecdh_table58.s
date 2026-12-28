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
	str x1, [x0, #2240]
	ldr x1, [x0, #2808]
	str x1, [x0, #2248]
	ldr x1, [x0, #2816]
	str x1, [x0, #2256]
	ldr x1, [x0, #2824]
	str x1, [x0, #2264]
	ldr x1, [x0, #2832]
	str x1, [x0, #2272]
	ldr x1, [x0, #2840]
	str x1, [x0, #2280]
	ldr x1, [x0, #2848]
	str x1, [x0, #2288]
	ldr x1, [x0, #2856]
	str x1, [x0, #2296]
	ldr x1, [x0, #2864]
	str x1, [x0, #2304]
	ldr x1, [x0, #3160]
	str x1, [x0, #2312]
	ldr x1, [x0, #3168]
	str x1, [x0, #2320]
	ldr x1, [x0, #3176]
	str x1, [x0, #2328]
	ldr x1, [x0, #3184]
	str x1, [x0, #2336]
	ldr x1, [x0, #3192]
	str x1, [x0, #2344]
	ldr x1, [x0, #3200]
	str x1, [x0, #2352]
	ldr x1, [x0, #3208]
	str x1, [x0, #2360]
	ldr x1, [x0, #3216]
	str x1, [x0, #2368]
	ldr x1, [x0, #3224]
	str x1, [x0, #2376]
	add x0, x0, #1088
	str x26, [x0, #4824]
	str x27, [x0, #4832]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tfwd58}
	umov x20, v30.d[1]
	ldr x26, [x0, #4824]
	ldr x27, [x0, #4832]
	sub x0, x0, #1088
	ldr x8, [x0, #2240]
	ldr x9, [x0, #2248]
	ldr x10, [x0, #2256]
	ldr x11, [x0, #2264]
	ldr x12, [x0, #2272]
	ldr x13, [x0, #2280]
	ldr x14, [x0, #2288]
	ldr x15, [x0, #2296]
	ldr x21, [x0, #2304]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2312]
	adds x8, x8, x2
	ldr x2, [x0, #2320]
	adcs x9, x9, x2
	ldr x2, [x0, #2328]
	adcs x10, x10, x2
	ldr x2, [x0, #2336]
	adcs x11, x11, x2
	ldr x2, [x0, #2344]
	adcs x12, x12, x2
	ldr x2, [x0, #2352]
	adcs x13, x13, x2
	ldr x2, [x0, #2360]
	adcs x14, x14, x2
	ldr x2, [x0, #2368]
	adcs x15, x15, x2
	ldr x2, [x0, #2376]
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
	add x1, x0, #4024
	add x2, x0, #1288
	ldp q0, q1, [x1, #0]
	stp q0, q1, [x2, #0]
	ldp q0, q1, [x1, #32]
	stp q0, q1, [x2, #32]
	ldp q0, q1, [x1, #64]
	stp q0, q1, [x2, #64]
	ldp q0, q1, [x1, #96]
	stp q0, q1, [x2, #96]
	ldp q0, q1, [x1, #128]
	stp q0, q1, [x2, #128]
	ldp q0, q1, [x1, #160]
	stp q0, q1, [x2, #160]
	ldp q0, q1, [x1, #192]
	stp q0, q1, [x2, #192]
	ldp q0, q1, [x1, #224]
	stp q0, q1, [x2, #224]
	ldp q0, q1, [x1, #256]
	stp q0, q1, [x2, #256]
	ldp q0, q1, [x1, #288]
	stp q0, q1, [x2, #288]
	ldp q0, q1, [x1, #320]
	stp q0, q1, [x2, #320]
	ldp q0, q1, [x1, #352]
	stp q0, q1, [x2, #352]
	ldp q0, q1, [x1, #384]
	stp q0, q1, [x2, #384]
	ldp q0, q1, [x1, #416]
	stp q0, q1, [x2, #416]
	ldp q0, q1, [x1, #448]
	stp q0, q1, [x2, #448]
	ldp q0, q1, [x1, #480]
	stp q0, q1, [x2, #480]
	ldp q0, q1, [x1, #512]
	stp q0, q1, [x2, #512]
	ldp q0, q1, [x1, #544]
	stp q0, q1, [x2, #544]
	ldp q0, q1, [x1, #576]
	stp q0, q1, [x2, #576]
	ldp q0, q1, [x1, #608]
	stp q0, q1, [x2, #608]
	add x1, x0, #3304
	add x2, x0, #1928
	ldp q0, q1, [x1, #0]
	stp q0, q1, [x2, #0]
	ldp q0, q1, [x1, #32]
	stp q0, q1, [x2, #32]
	ldp q0, q1, [x1, #64]
	stp q0, q1, [x2, #64]
	ldp q0, q1, [x1, #96]
	stp q0, q1, [x2, #96]
	ldp q0, q1, [x1, #128]
	stp q0, q1, [x2, #128]
	ldp q0, q1, [x1, #160]
	stp q0, q1, [x2, #160]
	ldp q0, q1, [x1, #192]
	stp q0, q1, [x2, #192]
	add x1, x0, #3528
	add x2, x0, #1088
	ldp q0, q1, [x1, #0]
	stp q0, q1, [x2, #0]
	ldp q0, q1, [x1, #32]
	stp q0, q1, [x2, #32]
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
	add x1, x0, #1288
	add x2, x0, #4024
	ldp q0, q1, [x1, #0]
	stp q0, q1, [x2, #0]
	ldp q0, q1, [x1, #32]
	stp q0, q1, [x2, #32]
	ldp q0, q1, [x1, #64]
	stp q0, q1, [x2, #64]
	ldp q0, q1, [x1, #96]
	stp q0, q1, [x2, #96]
	ldp q0, q1, [x1, #128]
	stp q0, q1, [x2, #128]
	ldp q0, q1, [x1, #160]
	stp q0, q1, [x2, #160]
	ldp q0, q1, [x1, #192]
	stp q0, q1, [x2, #192]
	ldp q0, q1, [x1, #224]
	stp q0, q1, [x2, #224]
	ldp q0, q1, [x1, #256]
	stp q0, q1, [x2, #256]
	ldp q0, q1, [x1, #288]
	stp q0, q1, [x2, #288]
	ldp q0, q1, [x1, #320]
	stp q0, q1, [x2, #320]
	ldp q0, q1, [x1, #352]
	stp q0, q1, [x2, #352]
	ldp q0, q1, [x1, #384]
	stp q0, q1, [x2, #384]
	ldp q0, q1, [x1, #416]
	stp q0, q1, [x2, #416]
	ldp q0, q1, [x1, #448]
	stp q0, q1, [x2, #448]
	ldp q0, q1, [x1, #480]
	stp q0, q1, [x2, #480]
	ldp q0, q1, [x1, #512]
	stp q0, q1, [x2, #512]
	ldp q0, q1, [x1, #544]
	stp q0, q1, [x2, #544]
	ldp q0, q1, [x1, #576]
	stp q0, q1, [x2, #576]
	ldp q0, q1, [x1, #608]
	stp q0, q1, [x2, #608]
	add x1, x0, #1928
	add x2, x0, #3304
	ldp q0, q1, [x1, #0]
	stp q0, q1, [x2, #0]
	ldp q0, q1, [x1, #32]
	stp q0, q1, [x2, #32]
	ldp q0, q1, [x1, #64]
	stp q0, q1, [x2, #64]
	ldp q0, q1, [x1, #96]
	stp q0, q1, [x2, #96]
	ldp q0, q1, [x1, #128]
	stp q0, q1, [x2, #128]
	ldp q0, q1, [x1, #160]
	stp q0, q1, [x2, #160]
	ldp q0, q1, [x1, #192]
	stp q0, q1, [x2, #192]
	add x1, x0, #1088
	add x2, x0, #3528
	ldp q0, q1, [x1, #0]
	stp q0, q1, [x2, #0]
	ldp q0, q1, [x1, #32]
	stp q0, q1, [x2, #32]
	ldr x1, [x0, #2152]
	str x1, [x0, #2240]
	ldr x1, [x0, #2160]
	str x1, [x0, #2248]
	ldr x1, [x0, #2168]
	str x1, [x0, #2256]
	ldr x1, [x0, #2176]
	str x1, [x0, #2264]
	ldr x1, [x0, #2184]
	str x1, [x0, #2272]
	ldr x1, [x0, #2192]
	str x1, [x0, #2280]
	ldr x1, [x0, #2200]
	str x1, [x0, #2288]
	ldr x1, [x0, #2208]
	str x1, [x0, #2296]
	ldr x1, [x0, #2216]
	str x1, [x0, #2304]
	umov x30, v25.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
