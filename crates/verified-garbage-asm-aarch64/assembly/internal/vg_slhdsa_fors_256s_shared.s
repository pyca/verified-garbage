// The functions of `src/internal/vg_slhdsa_fors_256s_shared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_fors_256s_shared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1280]
	str x20, [x0, #1288]
	str x21, [x0, #1296]
	str x23, [x0, #1304]
	str x24, [x0, #1312]
	str x25, [x0, #1320]
	str x26, [x0, #1328]
	str x27, [x0, #1336]
	str x30, [x0, #1344]
	add x19, x0, #0
	add x24, x1, #0
	add x20, x2, #0
	add x11, x19, #1792
	add x12, x19, #2048
	movz x13, #5, lsl #0
20:
	ldrb w9, [x11, #0]
	lsl x9, x9, #16
	ldrb w10, [x11, #1]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #2]
	orr x9, x9, x10
	lsr x9, x9, #10
	movz x10, #16383, lsl #0
	and x9, x9, x10
	str x9, [x12, #0]
	ldrb w9, [x11, #1]
	lsl x9, x9, #16
	ldrb w10, [x11, #2]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #3]
	orr x9, x9, x10
	lsr x9, x9, #4
	movz x10, #16383, lsl #0
	and x9, x9, x10
	str x9, [x12, #8]
	ldrb w9, [x11, #3]
	lsl x9, x9, #16
	ldrb w10, [x11, #4]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #5]
	orr x9, x9, x10
	lsr x9, x9, #6
	movz x10, #16383, lsl #0
	and x9, x9, x10
	str x9, [x12, #16]
	ldrb w9, [x11, #5]
	lsl x9, x9, #16
	ldrb w10, [x11, #6]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #7]
	orr x9, x9, x10
	lsr x9, x9, #8
	movz x10, #16383, lsl #0
	and x9, x9, x10
	str x9, [x12, #24]
	add x11, x11, #7
	add x12, x12, #32
	sub x13, x13, #1
	cbnz x13, 20b
	ldrb w9, [x11, #0]
	lsl x9, x9, #16
	ldrb w10, [x11, #1]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #2]
	orr x9, x9, x10
	lsr x9, x9, #10
	movz x10, #16383, lsl #0
	and x9, x9, x10
	str x9, [x12, #0]
	ldrb w9, [x11, #1]
	lsl x9, x9, #16
	ldrb w10, [x11, #2]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #3]
	orr x9, x9, x10
	lsr x9, x9, #4
	movz x10, #16383, lsl #0
	and x9, x9, x10
	str x9, [x12, #8]
	movz x23, #0, lsl #0
	movz x27, #0, lsl #0
21:
	lsl x9, x23, #3
	add x9, x9, x19
	ldr x21, [x9, #2048]
	movi v16.2d, #0
	str q16, [x24, #0]
	str q16, [x24, #16]
	str q16, [x24, #32]
	str q16, [x24, #48]
	str q16, [x24, #64]
	str q16, [x24, #80]
	str q16, [x24, #96]
	str q16, [x24, #112]
	str q16, [x24, #128]
	str q16, [x24, #144]
	str q16, [x24, #160]
	str q16, [x24, #176]
	str q16, [x24, #192]
	str q16, [x24, #208]
	str q16, [x24, #224]
	str q16, [x24, #240]
	str q16, [x24, #256]
	str q16, [x24, #272]
	str q16, [x24, #288]
	str q16, [x24, #304]
	str q16, [x24, #320]
	str q16, [x24, #336]
	str q16, [x24, #352]
	str q16, [x24, #368]
	str q16, [x24, #384]
	str q16, [x24, #400]
	str q16, [x24, #416]
	str q16, [x24, #432]
	str q16, [x24, #448]
	str q16, [x24, #464]
	movz x25, #0, lsl #0
22:
	movz x26, #0, lsl #0
23:
	add x10, x27, x25
	add x10, x10, x26
	movz w9, #1536, lsl #16
	str w9, [x19, #3184]
	rev w9, w20
	str w9, [x19, #3188]
	movz w9, #0, lsl #16
	str w9, [x19, #3192]
	add x11, x10, #0
	rev w9, w11
	str w9, [x19, #3196]
	ldr q16, [x19, #1664]
	str q16, [x19, #3200]
	ldr q16, [x19, #1680]
	str q16, [x19, #3216]
	movz w9, #1536, lsl #16
	str w9, [x19, #3312]
	rev w9, w20
	str w9, [x19, #3316]
	movz w9, #0, lsl #16
	str w9, [x19, #3320]
	add x11, x10, #1
	rev w9, w11
	str w9, [x19, #3324]
	ldr q16, [x19, #1664]
	str q16, [x19, #3328]
	ldr q16, [x19, #1680]
	str q16, [x19, #3344]
	movz w9, #1536, lsl #16
	str w9, [x19, #3440]
	rev w9, w20
	str w9, [x19, #3444]
	movz w9, #0, lsl #16
	str w9, [x19, #3448]
	add x11, x10, #2
	rev w9, w11
	str w9, [x19, #3452]
	ldr q16, [x19, #1664]
	str q16, [x19, #3456]
	ldr q16, [x19, #1680]
	str q16, [x19, #3472]
	movz w9, #1536, lsl #16
	str w9, [x19, #3568]
	rev w9, w20
	str w9, [x19, #3572]
	movz w9, #0, lsl #16
	str w9, [x19, #3576]
	add x11, x10, #3
	rev w9, w11
	str w9, [x19, #3580]
	ldr q16, [x19, #1664]
	str q16, [x19, #3584]
	ldr q16, [x19, #1680]
	str q16, [x19, #3600]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #96, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #48]
	blr x16
	add x11, x25, x26
	add x12, x11, #0
	eor x12, x12, x21
	sub x12, x12, #1
	lsr x12, x12, #63
	movz x13, #0, lsl #0
	sub x12, x13, x12
	ldr x13, [x19, #3200]
	and x13, x13, x12
	ldr x14, [x24, #0]
	eor x14, x14, x13
	str x14, [x24, #0]
	ldr x13, [x19, #3208]
	and x13, x13, x12
	ldr x14, [x24, #8]
	eor x14, x14, x13
	str x14, [x24, #8]
	ldr x13, [x19, #3216]
	and x13, x13, x12
	ldr x14, [x24, #16]
	eor x14, x14, x13
	str x14, [x24, #16]
	ldr x13, [x19, #3224]
	and x13, x13, x12
	ldr x14, [x24, #24]
	eor x14, x14, x13
	str x14, [x24, #24]
	add x12, x11, #1
	eor x12, x12, x21
	sub x12, x12, #1
	lsr x12, x12, #63
	movz x13, #0, lsl #0
	sub x12, x13, x12
	ldr x13, [x19, #3328]
	and x13, x13, x12
	ldr x14, [x24, #0]
	eor x14, x14, x13
	str x14, [x24, #0]
	ldr x13, [x19, #3336]
	and x13, x13, x12
	ldr x14, [x24, #8]
	eor x14, x14, x13
	str x14, [x24, #8]
	ldr x13, [x19, #3344]
	and x13, x13, x12
	ldr x14, [x24, #16]
	eor x14, x14, x13
	str x14, [x24, #16]
	ldr x13, [x19, #3352]
	and x13, x13, x12
	ldr x14, [x24, #24]
	eor x14, x14, x13
	str x14, [x24, #24]
	add x12, x11, #2
	eor x12, x12, x21
	sub x12, x12, #1
	lsr x12, x12, #63
	movz x13, #0, lsl #0
	sub x12, x13, x12
	ldr x13, [x19, #3456]
	and x13, x13, x12
	ldr x14, [x24, #0]
	eor x14, x14, x13
	str x14, [x24, #0]
	ldr x13, [x19, #3464]
	and x13, x13, x12
	ldr x14, [x24, #8]
	eor x14, x14, x13
	str x14, [x24, #8]
	ldr x13, [x19, #3472]
	and x13, x13, x12
	ldr x14, [x24, #16]
	eor x14, x14, x13
	str x14, [x24, #16]
	ldr x13, [x19, #3480]
	and x13, x13, x12
	ldr x14, [x24, #24]
	eor x14, x14, x13
	str x14, [x24, #24]
	add x12, x11, #3
	eor x12, x12, x21
	sub x12, x12, #1
	lsr x12, x12, #63
	movz x13, #0, lsl #0
	sub x12, x13, x12
	ldr x13, [x19, #3584]
	and x13, x13, x12
	ldr x14, [x24, #0]
	eor x14, x14, x13
	str x14, [x24, #0]
	ldr x13, [x19, #3592]
	and x13, x13, x12
	ldr x14, [x24, #8]
	eor x14, x14, x13
	str x14, [x24, #8]
	ldr x13, [x19, #3600]
	and x13, x13, x12
	ldr x14, [x24, #16]
	eor x14, x14, x13
	str x14, [x24, #16]
	ldr x13, [x19, #3608]
	and x13, x13, x12
	ldr x14, [x24, #24]
	eor x14, x14, x13
	str x14, [x24, #24]
	movz w9, #768, lsl #16
	str w9, [x19, #3184]
	movz w9, #768, lsl #16
	str w9, [x19, #3312]
	movz w9, #768, lsl #16
	str w9, [x19, #3440]
	movz w9, #768, lsl #16
	str w9, [x19, #3568]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #96, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #48]
	blr x16
	add x10, x26, #0
	lsl x10, x10, #5
	add x10, x10, x19
	ldr q16, [x19, #3200]
	str q16, [x10, #12480]
	ldr q16, [x19, #3216]
	str q16, [x10, #12496]
	ldr q16, [x19, #3328]
	str q16, [x10, #12512]
	ldr q16, [x19, #3344]
	str q16, [x10, #12528]
	ldr q16, [x19, #3456]
	str q16, [x10, #12544]
	ldr q16, [x19, #3472]
	str q16, [x10, #12560]
	ldr q16, [x19, #3584]
	str q16, [x10, #12576]
	ldr q16, [x19, #3600]
	str q16, [x10, #12592]
	add x26, x26, #4
	sub x9, x26, #512
	cbnz x9, 23b
	add x10, x24, #32
	add x11, x27, x25
	add x9, x25, #0
	str x9, [x19, #1496]
	add x9, x11, #0
	str x9, [x19, #1504]
	movz x9, #3, lsl #0
	str x9, [x19, #1512]
	add x9, x20, #0
	str x9, [x19, #1520]
	add x0, x19, #0
	movz x1, #12480, lsl #0
	add x1, x19, x1
	movz x2, #512, lsl #0
	movz x3, #0, lsl #0
	add x4, x10, #0
	add x5, x21, #0
	bl {vg_slhdsa_levels_n32_shared}
	lsr x10, x25, #9
	lsl x10, x10, #5
	add x10, x10, x19
	ldr q16, [x19, #12480]
	str q16, [x10, #29120]
	ldr q16, [x19, #12496]
	str q16, [x10, #29136]
	add x25, x25, #512
	movz x10, #16384, lsl #0
	sub x9, x25, x10
	cbnz x9, 22b
	add x9, x19, #0
24:
	ldr q16, [x9, #29120]
	str q16, [x9, #12480]
	add x9, x9, #16
	sub x10, x9, x19
	sub x10, x10, #1024
	cbnz x10, 24b
	add x10, x24, #320
	movz x9, #0, lsl #0
	str x9, [x19, #1496]
	add x9, x27, #0
	str x9, [x19, #1504]
	movz x9, #3, lsl #0
	str x9, [x19, #1512]
	add x9, x20, #0
	str x9, [x19, #1520]
	add x0, x19, #0
	movz x1, #12480, lsl #0
	add x1, x19, x1
	movz x2, #32, lsl #0
	movz x3, #9, lsl #0
	add x4, x10, #0
	add x5, x21, #0
	bl {vg_slhdsa_levels_n32_shared}
	add x10, x23, #0
	lsl x10, x10, #5
	add x10, x10, x19
	ldr q16, [x19, #12480]
	str q16, [x10, #3712]
	ldr q16, [x19, #12496]
	str q16, [x10, #3728]
	add x24, x24, #480
	movz x10, #16384, lsl #0
	add x27, x27, x10
	add x23, x23, #1
	sub x9, x23, #22
	cbnz x9, 21b
	movz w9, #1024, lsl #16
	str w9, [x19, #3696]
	rev w9, w20
	str w9, [x19, #3700]
	movz w9, #0, lsl #16
	str w9, [x19, #3704]
	movz w9, #0, lsl #16
	str w9, [x19, #3708]
	add x0, x19, #3648
	movz x1, #2208, lsl #0
	movz x2, #768, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #48]
	blr x16
	ldr q16, [x19, #3712]
	str q16, [x19, #1984]
	ldr q16, [x19, #3728]
	str q16, [x19, #2000]
	ldr x20, [x19, #1288]
	ldr x21, [x19, #1296]
	ldr x23, [x19, #1304]
	ldr x24, [x19, #1312]
	ldr x25, [x19, #1320]
	ldr x26, [x19, #1328]
	ldr x27, [x19, #1336]
	ldr x30, [x19, #1344]
	ldr x19, [x19, #1280]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
