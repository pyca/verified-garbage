// The functions of `src/internal/vg_inv9.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv9:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #3304]
	str x21, [x0, #3312]
	str x22, [x0, #3320]
	str x23, [x0, #3328]
	str x24, [x0, #3336]
	str x25, [x0, #3344]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #21, lsl #0
	ldr x2, [x0, #3352]
	str x2, [x0, #4104]
	ldr x2, [x0, #3360]
	str x2, [x0, #4112]
	ldr x2, [x0, #3368]
	str x2, [x0, #4120]
	ldr x2, [x0, #3376]
	str x2, [x0, #4128]
	ldr x2, [x0, #3384]
	str x2, [x0, #4136]
	ldr x2, [x0, #3392]
	str x2, [x0, #4144]
	ldr x2, [x0, #3400]
	str x2, [x0, #4152]
	ldr x2, [x0, #3408]
	str x2, [x0, #4160]
	ldr x2, [x0, #3416]
	str x2, [x0, #4168]
	str x12, [x0, #4176]
	ldr x2, [x0, #3424]
	str x2, [x0, #4192]
	ldr x2, [x0, #3432]
	str x2, [x0, #4200]
	ldr x2, [x0, #3440]
	str x2, [x0, #4208]
	ldr x2, [x0, #3448]
	str x2, [x0, #4216]
	ldr x2, [x0, #3456]
	str x2, [x0, #4224]
	ldr x2, [x0, #3464]
	str x2, [x0, #4232]
	ldr x2, [x0, #3472]
	str x2, [x0, #4240]
	ldr x2, [x0, #3480]
	str x2, [x0, #4248]
	ldr x2, [x0, #3488]
	str x2, [x0, #4256]
	str x12, [x0, #4264]
	str x12, [x0, #4280]
	str x12, [x0, #4288]
	str x12, [x0, #4296]
	str x12, [x0, #4304]
	str x12, [x0, #4312]
	str x12, [x0, #4320]
	str x12, [x0, #4328]
	str x12, [x0, #4336]
	str x12, [x0, #4344]
	str x12, [x0, #4352]
	ldr x2, [x0, #3496]
	str x2, [x0, #4368]
	ldr x2, [x0, #3504]
	str x2, [x0, #4376]
	ldr x2, [x0, #3512]
	str x2, [x0, #4384]
	ldr x2, [x0, #3520]
	str x2, [x0, #4392]
	ldr x2, [x0, #3528]
	str x2, [x0, #4400]
	ldr x2, [x0, #3536]
	str x2, [x0, #4408]
	ldr x2, [x0, #3544]
	str x2, [x0, #4416]
	ldr x2, [x0, #3552]
	str x2, [x0, #4424]
	ldr x2, [x0, #3560]
	str x2, [x0, #4432]
	str x12, [x0, #4440]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #4104]
	ldr x3, [x0, #4192]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	movz x24, #4096, lsl #0
	add x24, x24, x0
	movz x21, #4184, lsl #0
	add x21, x21, x0
	movz x22, #10, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_fg}
	umov x30, v31.d[0]
	str x1, [x0, #4448]
	movz x21, #4360, lsl #0
	add x21, x21, x0
	add x1, x0, #3352
	movz x22, #9, lsl #0
	ldr x8, [x0, #3568]
	movz x24, #4272, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl {vg_inv_ab}
	umov x30, v31.d[0]
	movz x17, #4344, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #4448]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #4352]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4280]
	ldr x2, [x0, #3352]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4280]
	ldr x3, [x0, #4288]
	ldr x2, [x0, #3360]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4288]
	ldr x3, [x0, #4296]
	ldr x2, [x0, #3368]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4296]
	ldr x3, [x0, #4304]
	ldr x2, [x0, #3376]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4304]
	ldr x3, [x0, #4312]
	ldr x2, [x0, #3384]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4312]
	ldr x3, [x0, #4320]
	ldr x2, [x0, #3392]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4320]
	ldr x3, [x0, #4328]
	ldr x2, [x0, #3400]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4328]
	ldr x3, [x0, #4336]
	ldr x2, [x0, #3408]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4336]
	ldr x3, [x0, #4344]
	ldr x2, [x0, #3416]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4344]
	ldr x3, [x0, #4352]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4352]
	ldr x3, [x0, #4280]
	ldr x2, [x0, #3352]
	subs x3, x3, x2
	str x3, [x0, #4280]
	ldr x3, [x0, #4288]
	ldr x2, [x0, #3360]
	sbcs x3, x3, x2
	str x3, [x0, #4288]
	ldr x3, [x0, #4296]
	ldr x2, [x0, #3368]
	sbcs x3, x3, x2
	str x3, [x0, #4296]
	ldr x3, [x0, #4304]
	ldr x2, [x0, #3376]
	sbcs x3, x3, x2
	str x3, [x0, #4304]
	ldr x3, [x0, #4312]
	ldr x2, [x0, #3384]
	sbcs x3, x3, x2
	str x3, [x0, #4312]
	ldr x3, [x0, #4320]
	ldr x2, [x0, #3392]
	sbcs x3, x3, x2
	str x3, [x0, #4320]
	ldr x3, [x0, #4328]
	ldr x2, [x0, #3400]
	sbcs x3, x3, x2
	str x3, [x0, #4328]
	ldr x3, [x0, #4336]
	ldr x2, [x0, #3408]
	sbcs x3, x3, x2
	str x3, [x0, #4336]
	ldr x3, [x0, #4344]
	ldr x2, [x0, #3416]
	sbcs x3, x3, x2
	str x3, [x0, #4344]
	ldr x3, [x0, #4352]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #4352]
	ldr x3, [x0, #4352]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #4280]
	ldr x2, [x0, #3352]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #4280]
	ldr x3, [x0, #4288]
	ldr x2, [x0, #3360]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4288]
	ldr x3, [x0, #4296]
	ldr x2, [x0, #3368]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4296]
	ldr x3, [x0, #4304]
	ldr x2, [x0, #3376]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4304]
	ldr x3, [x0, #4312]
	ldr x2, [x0, #3384]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4312]
	ldr x3, [x0, #4320]
	ldr x2, [x0, #3392]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4320]
	ldr x3, [x0, #4328]
	ldr x2, [x0, #3400]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4328]
	ldr x3, [x0, #4336]
	ldr x2, [x0, #3408]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4336]
	ldr x3, [x0, #4344]
	ldr x2, [x0, #3416]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #4344]
	ldr x3, [x0, #4352]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #4352]
	str x12, [x0, #4192]
	str x12, [x0, #4200]
	str x12, [x0, #4208]
	str x12, [x0, #4216]
	str x12, [x0, #4224]
	str x12, [x0, #4232]
	str x12, [x0, #4240]
	str x12, [x0, #4248]
	str x12, [x0, #4256]
	movz x7, #0, lsl #0
	ldr x8, [x0, #4192]
	ldr x9, [x0, #4200]
	ldr x10, [x0, #4208]
	ldr x11, [x0, #4216]
	ldr x12, [x0, #4224]
	ldr x13, [x0, #4232]
	ldr x14, [x0, #4240]
	ldr x15, [x0, #4248]
	ldr x21, [x0, #4256]
	ldr x2, [x0, #4280]
	subs x8, x8, x2
	ldr x2, [x0, #4288]
	sbcs x9, x9, x2
	ldr x2, [x0, #4296]
	sbcs x10, x10, x2
	ldr x2, [x0, #4304]
	sbcs x11, x11, x2
	ldr x2, [x0, #4312]
	sbcs x12, x12, x2
	ldr x2, [x0, #4320]
	sbcs x13, x13, x2
	ldr x2, [x0, #4328]
	sbcs x14, x14, x2
	ldr x2, [x0, #4336]
	sbcs x15, x15, x2
	ldr x2, [x0, #4344]
	sbcs x21, x21, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3352]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3360]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3368]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3376]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3384]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #3392]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #3400]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #3408]
	and x2, x2, x17
	adcs x15, x15, x2
	ldr x2, [x0, #3416]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2152]
	str x9, [x0, #2160]
	str x10, [x0, #2168]
	str x11, [x0, #2176]
	str x12, [x0, #2184]
	str x13, [x0, #2192]
	str x14, [x0, #2200]
	str x15, [x0, #2208]
	str x21, [x0, #2216]
	movz x12, #0, lsl #0
	ldr x3, [x0, #4176]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #4280]
	ldr x2, [x0, #2152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #4288]
	ldr x2, [x0, #2160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #4296]
	ldr x2, [x0, #2168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ldr x1, [x0, #4304]
	ldr x2, [x0, #2176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #4312]
	ldr x2, [x0, #2184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2184]
	ldr x1, [x0, #4320]
	ldr x2, [x0, #2192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2192]
	ldr x1, [x0, #4328]
	ldr x2, [x0, #2200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2200]
	ldr x1, [x0, #4336]
	ldr x2, [x0, #2208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2208]
	ldr x1, [x0, #4344]
	ldr x2, [x0, #2216]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2216]
	ldr x19, [x0, #3304]
	ldr x21, [x0, #3312]
	ldr x22, [x0, #3320]
	ldr x23, [x0, #3328]
	ldr x24, [x0, #3336]
	ldr x25, [x0, #3344]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
