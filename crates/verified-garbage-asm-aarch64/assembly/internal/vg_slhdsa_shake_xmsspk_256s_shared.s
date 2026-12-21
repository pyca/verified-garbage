// The functions of `src/internal/vg_slhdsa_shake_xmsspk_256s_shared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_256s_shared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1152]
	str x20, [x0, #1160]
	str x21, [x0, #1168]
	str x22, [x0, #1176]
	str x23, [x0, #1184]
	str x24, [x0, #1192]
	str x25, [x0, #1200]
	str x26, [x0, #1208]
	str x30, [x0, #1216]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x2, #0
	movz x12, #0, lsl #0
	movz x11, #15, lsl #0
	add x14, x19, #1984
	add x15, x19, #1856
	movz x13, #32, lsl #0
20:
	ldrb w9, [x14, #0]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x15, #0]
	strb w9, [x15, #1]
	add x12, x12, x10
	add x12, x12, x9
	add x14, x14, #1
	add x15, x15, #2
	sub x13, x13, #1
	cbnz x13, 20b
	movz x13, #960, lsl #0
	sub x13, x13, x12
	lsr x10, x13, #8
	and x10, x10, x11
	strb w10, [x19, #1920]
	lsr x10, x13, #4
	and x10, x10, x11
	strb w10, [x19, #1921]
	and x10, x13, x11
	strb w10, [x19, #1922]
	movz x22, #0, lsl #0
	movz x10, #0, lsl #0
	str x10, [x19, #1360]
	str x10, [x19, #1368]
21:
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x13, x19, x11
	ldrb w14, [x13, #1360]
	add x14, x14, #1
	strb w14, [x13, #1360]
	add x10, x10, #1
	sub x9, x10, #67
	cbnz x9, 21b
	movz x10, #0, lsl #0
	movz x12, #0, lsl #0
22:
	add x13, x19, x10
	ldrb w14, [x13, #1360]
	strb w12, [x13, #1360]
	add x12, x12, x14
	add x10, x10, #1
	sub x9, x10, #16
	cbnz x9, 22b
	movz x10, #0, lsl #0
23:
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x13, x19, x11
	ldrb w14, [x13, #1360]
	add x12, x19, x14
	strb w10, [x12, #1280]
	add x14, x14, #1
	strb w14, [x13, #1360]
	add x10, x10, #1
	sub x9, x10, #67
	cbnz x9, 23b
	ldrb w11, [x19, #1346]
	strb w11, [x19, #1347]
24:
	movz x24, #15, lsl #0
	add x10, x19, x22
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3184]
	rev w9, w20
	str w9, [x19, #3188]
	rev w9, w10
	str w9, [x19, #3192]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
	ldr q16, [x12, #16]
	str q16, [x19, #3216]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x10, x19, x22
	ldrb w10, [x10, #1281]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3312]
	rev w9, w20
	str w9, [x19, #3316]
	rev w9, w10
	str w9, [x19, #3320]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3328]
	ldr q16, [x12, #16]
	str q16, [x19, #3344]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x10, x19, x22
	ldrb w10, [x10, #1282]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3440]
	rev w9, w20
	str w9, [x19, #3444]
	rev w9, w10
	str w9, [x19, #3448]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3456]
	ldr q16, [x12, #16]
	str q16, [x19, #3472]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x10, x19, x22
	ldrb w10, [x10, #1283]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3568]
	rev w9, w20
	str w9, [x19, #3572]
	rev w9, w10
	str w9, [x19, #3576]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3584]
	ldr q16, [x12, #16]
	str q16, [x19, #3600]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x23, x24, #0
	sub x9, x24, #15
	cbz x9, 25f
26:
	rev w9, w23
	str w9, [x19, #3196]
	rev w9, w23
	str w9, [x19, #3324]
	rev w9, w23
	str w9, [x19, #3452]
	rev w9, w23
	str w9, [x19, #3580]
	add x10, x19, x22
	ldrb w10, [x10, #1282]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 27f
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #96, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #32]
	blr x16
	b 28f
27:
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #96, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #40]
	blr x16
28:
	add x10, x19, x22
	ldrb w10, [x10, #1283]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 29f
	add x10, x19, x22
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 211f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
	ldr q16, [x12, #16]
	str q16, [x19, #3216]
211:
	add x10, x19, x22
	ldrb w10, [x10, #1281]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 212f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3328]
	ldr q16, [x12, #16]
	str q16, [x19, #3344]
212:
	add x10, x19, x22
	ldrb w10, [x10, #1282]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 213f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3456]
	ldr q16, [x12, #16]
	str q16, [x19, #3472]
213:
	add x10, x19, x22
	ldrb w10, [x10, #1283]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 214f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3584]
	ldr q16, [x12, #16]
	str q16, [x19, #3600]
214:
	add x23, x23, #1
	sub x9, x23, #15
	b 210f
29:
	add x23, x23, #1
	sub x9, x23, #15
210:
	cbnz x9, 26b
25:
	add x10, x19, x22
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3200]
	str q16, [x12, #3712]
	ldr q16, [x19, #3216]
	str q16, [x12, #3728]
	add x10, x19, x22
	ldrb w10, [x10, #1281]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3328]
	str q16, [x12, #3712]
	ldr q16, [x19, #3344]
	str q16, [x12, #3728]
	add x10, x19, x22
	ldrb w10, [x10, #1282]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3456]
	str q16, [x12, #3712]
	ldr q16, [x19, #3472]
	str q16, [x12, #3728]
	add x10, x19, x22
	ldrb w10, [x10, #1283]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3584]
	str q16, [x12, #3712]
	ldr q16, [x19, #3600]
	str q16, [x12, #3728]
	add x22, x22, #4
	sub x9, x22, #67
	lsr x9, x9, #63
	cbnz x9, 24b
	movz w9, #256, lsl #16
	str w9, [x19, #3696]
	rev w9, w20
	str w9, [x19, #3700]
	movz w9, #0, lsl #16
	str w9, [x19, #3704]
	movz w9, #0, lsl #16
	str w9, [x19, #3708]
	add x0, x19, #3648
	movz x1, #2208, lsl #0
	movz x2, #2208, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #32]
	blr x16
	ldr q16, [x19, #3712]
	str q16, [x19, #3200]
	ldr q16, [x19, #3728]
	str q16, [x19, #3216]
	movz x25, #0, lsl #0
	add x26, x20, #0
215:
	add x12, x25, #0
	lsl x12, x12, #5
	add x12, x12, x21
	add x12, x12, #2144
	movz x9, #1, lsl #0
	and x9, x26, x9
	cbz x9, 216f
	ldr q16, [x19, #3200]
	str q16, [x19, #3232]
	ldr q16, [x19, #3216]
	str q16, [x19, #3248]
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
	ldr q16, [x12, #16]
	str q16, [x19, #3216]
	b 217f
216:
	ldr q16, [x12, #0]
	str q16, [x19, #3232]
	ldr q16, [x12, #16]
	str q16, [x19, #3248]
217:
	movz w9, #512, lsl #16
	str w9, [x19, #3184]
	movz w9, #0, lsl #16
	str w9, [x19, #3188]
	add x10, x25, #1
	rev w9, w10
	str w9, [x19, #3192]
	lsr x26, x26, #1
	rev w9, w26
	str w9, [x19, #3196]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #128, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #32]
	blr x16
	add x25, x25, #1
	sub x9, x25, #8
	cbnz x9, 215b
	ldr q16, [x19, #3200]
	str q16, [x19, #1984]
	ldr q16, [x19, #3216]
	str q16, [x19, #2000]
	ldr x20, [x19, #1160]
	ldr x21, [x19, #1168]
	ldr x22, [x19, #1176]
	ldr x23, [x19, #1184]
	ldr x24, [x19, #1192]
	ldr x25, [x19, #1200]
	ldr x26, [x19, #1208]
	ldr x30, [x19, #1216]
	ldr x19, [x19, #1152]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
