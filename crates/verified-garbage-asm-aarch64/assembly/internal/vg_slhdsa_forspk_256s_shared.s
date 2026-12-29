// The functions of `src/internal/vg_slhdsa_forspk_256s_shared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_forspk_256s_shared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1280]
	str x20, [x0, #1288]
	str x21, [x0, #1296]
	str x22, [x0, #1304]
	str x23, [x0, #1312]
	str x24, [x0, #1320]
	str x25, [x0, #1328]
	str x30, [x0, #1336]
	add x19, x0, #0
	add x21, x1, #0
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
	movz x22, #18, lsl #0
21:
	add x24, x19, #0
	add x25, x22, #0
22:
	lsl x11, x25, #3
	add x11, x11, x19
	ldr x11, [x11, #2048]
	lsl x13, x25, #14
	add x10, x11, x13
	movz x13, #480, lsl #0
	mul x12, x25, x13
	add x12, x12, x21
	movz w9, #768, lsl #16
	str w9, [x24, #3184]
	rev w9, w20
	str w9, [x24, #3188]
	movz w9, #0, lsl #16
	str w9, [x24, #3192]
	rev w9, w10
	str w9, [x24, #3196]
	ldr q16, [x12, #0]
	str q16, [x24, #3200]
	ldr q16, [x12, #16]
	str q16, [x24, #3216]
	add x24, x24, #128
	add x25, x25, #1
	sub x9, x25, x22
	sub x9, x9, #4
	cbnz x9, 22b
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #96, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #40]
	blr x16
	movz x23, #0, lsl #0
23:
	add x24, x19, #0
	add x25, x22, #0
24:
	ldr w10, [x24, #3196]
	rev w10, w10
	movz x13, #480, lsl #0
	mul x12, x25, x13
	add x12, x12, x21
	add x13, x23, #0
	lsl x13, x13, #5
	add x12, x12, x13
	add x12, x12, #32
	movz x9, #1, lsl #0
	and x9, x10, x9
	cbz x9, 25f
	ldr q16, [x24, #3200]
	str q16, [x24, #3232]
	ldr q16, [x24, #3216]
	str q16, [x24, #3248]
	ldr q16, [x12, #0]
	str q16, [x24, #3200]
	ldr q16, [x12, #16]
	str q16, [x24, #3216]
	b 26f
25:
	ldr q16, [x12, #0]
	str q16, [x24, #3232]
	ldr q16, [x12, #16]
	str q16, [x24, #3248]
26:
	lsr x10, x10, #1
	add x11, x23, #1
	rev w9, w11
	str w9, [x24, #3192]
	rev w9, w10
	str w9, [x24, #3196]
	add x24, x24, #128
	add x25, x25, #1
	sub x9, x25, x22
	sub x9, x9, #4
	cbnz x9, 24b
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #128, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	ldr x16, [sp, #40]
	blr x16
	add x23, x23, #1
	sub x9, x23, #14
	cbnz x9, 23b
	add x24, x19, #0
	add x25, x22, #0
27:
	add x11, x25, #0
	lsl x11, x11, #5
	add x11, x11, x19
	ldr q16, [x24, #3200]
	str q16, [x11, #3712]
	ldr q16, [x24, #3216]
	str q16, [x11, #3728]
	add x24, x24, #128
	add x25, x25, #1
	sub x9, x25, x22
	sub x9, x9, #4
	cbnz x9, 27b
	add x9, x22, #0
	sub x22, x22, #4
	lsr x13, x22, #63
	sub x13, x13, #1
	and x22, x22, x13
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
	ldr x16, [sp, #40]
	blr x16
	ldr q16, [x19, #3712]
	str q16, [x19, #1984]
	ldr q16, [x19, #3728]
	str q16, [x19, #2000]
	ldr x20, [x19, #1288]
	ldr x21, [x19, #1296]
	ldr x22, [x19, #1304]
	ldr x23, [x19, #1312]
	ldr x24, [x19, #1320]
	ldr x25, [x19, #1328]
	ldr x30, [x19, #1336]
	ldr x19, [x19, #1280]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
