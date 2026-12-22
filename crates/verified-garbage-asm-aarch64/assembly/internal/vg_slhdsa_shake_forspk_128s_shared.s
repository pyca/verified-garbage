// The functions of `src/internal/vg_slhdsa_shake_forspk_128s_shared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_128s_shared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1280]
	str x20, [x0, #1288]
	str x21, [x0, #1296]
	str x22, [x0, #1304]
	str x23, [x0, #1312]
	str x24, [x0, #1320]
	str x25, [x0, #1328]
	str x26, [x0, #1336]
	str x27, [x0, #1344]
	str x30, [x0, #1352]
	add x19, x0, #0
	add x21, x1, #0
	add x20, x2, #0
	add x11, x19, #1792
	add x12, x19, #2048
	movz x13, #3, lsl #0
20:
	ldrb w9, [x11, #0]
	lsl x9, x9, #16
	ldrb w10, [x11, #1]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #2]
	orr x9, x9, x10
	lsr x9, x9, #12
	movz x10, #4095, lsl #0
	and x9, x9, x10
	str x9, [x12, #0]
	ldrb w9, [x11, #1]
	lsl x9, x9, #16
	ldrb w10, [x11, #2]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #3]
	orr x9, x9, x10
	lsr x9, x9, #8
	movz x10, #4095, lsl #0
	and x9, x9, x10
	str x9, [x12, #8]
	ldrb w9, [x11, #3]
	lsl x9, x9, #16
	ldrb w10, [x11, #4]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #5]
	orr x9, x9, x10
	lsr x9, x9, #12
	movz x10, #4095, lsl #0
	and x9, x9, x10
	str x9, [x12, #16]
	ldrb w9, [x11, #4]
	lsl x9, x9, #16
	ldrb w10, [x11, #5]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #6]
	orr x9, x9, x10
	lsr x9, x9, #8
	movz x10, #4095, lsl #0
	and x9, x9, x10
	str x9, [x12, #24]
	add x11, x11, #6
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
	lsr x9, x9, #12
	movz x10, #4095, lsl #0
	and x9, x9, x10
	str x9, [x12, #0]
	ldrb w9, [x11, #1]
	lsl x9, x9, #16
	ldrb w10, [x11, #2]
	lsl x10, x10, #8
	orr x9, x9, x10
	ldrb w10, [x11, #3]
	orr x9, x9, x10
	lsr x9, x9, #8
	movz x10, #4095, lsl #0
	and x9, x9, x10
	str x9, [x12, #8]
	movz x22, #0, lsl #0
21:
	add x10, x22, #0
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	lsl x11, x10, #3
	add x11, x11, x19
	ldr x11, [x11, #2048]
	lsl x13, x10, #12
	add x24, x11, x13
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	movz w9, #768, lsl #16
	str w9, [x19, #3168]
	rev w9, w20
	str w9, [x19, #3172]
	movz w9, #0, lsl #16
	str w9, [x19, #3176]
	rev w9, w24
	str w9, [x19, #3180]
	ldr q16, [x12, #0]
	str q16, [x19, #3184]
	add x10, x22, #1
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	lsl x11, x10, #3
	add x11, x11, x19
	ldr x11, [x11, #2048]
	lsl x13, x10, #12
	add x25, x11, x13
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	movz w9, #768, lsl #16
	str w9, [x19, #3296]
	rev w9, w20
	str w9, [x19, #3300]
	movz w9, #0, lsl #16
	str w9, [x19, #3304]
	rev w9, w25
	str w9, [x19, #3308]
	ldr q16, [x12, #0]
	str q16, [x19, #3312]
	add x10, x22, #2
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	lsl x11, x10, #3
	add x11, x11, x19
	ldr x11, [x11, #2048]
	lsl x13, x10, #12
	add x26, x11, x13
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	movz w9, #768, lsl #16
	str w9, [x19, #3424]
	rev w9, w20
	str w9, [x19, #3428]
	movz w9, #0, lsl #16
	str w9, [x19, #3432]
	rev w9, w26
	str w9, [x19, #3436]
	ldr q16, [x12, #0]
	str q16, [x19, #3440]
	add x10, x22, #3
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	lsl x11, x10, #3
	add x11, x11, x19
	ldr x11, [x11, #2048]
	lsl x13, x10, #12
	add x27, x11, x13
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	movz w9, #768, lsl #16
	str w9, [x19, #3552]
	rev w9, w20
	str w9, [x19, #3556]
	movz w9, #0, lsl #16
	str w9, [x19, #3560]
	rev w9, w27
	str w9, [x19, #3564]
	ldr q16, [x12, #0]
	str q16, [x19, #3568]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #64, lsl #0
	add x3, x0, #48
	add x4, x19, #0
	ldr x16, [sp, #40]
	blr x16
	movz x23, #0, lsl #0
22:
	add x10, x22, #0
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	add x13, x23, #0
	lsl x13, x13, #4
	add x12, x12, x13
	add x12, x12, #16
	movz x9, #1, lsl #0
	and x9, x24, x9
	cbz x9, 23f
	ldr q16, [x19, #3184]
	str q16, [x19, #3200]
	ldr q16, [x12, #0]
	str q16, [x19, #3184]
	b 24f
23:
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
24:
	lsr x24, x24, #1
	add x10, x23, #1
	rev w9, w10
	str w9, [x19, #3176]
	rev w9, w24
	str w9, [x19, #3180]
	add x10, x22, #1
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	add x13, x23, #0
	lsl x13, x13, #4
	add x12, x12, x13
	add x12, x12, #16
	movz x9, #1, lsl #0
	and x9, x25, x9
	cbz x9, 25f
	ldr q16, [x19, #3312]
	str q16, [x19, #3328]
	ldr q16, [x12, #0]
	str q16, [x19, #3312]
	b 26f
25:
	ldr q16, [x12, #0]
	str q16, [x19, #3328]
26:
	lsr x25, x25, #1
	add x10, x23, #1
	rev w9, w10
	str w9, [x19, #3304]
	rev w9, w25
	str w9, [x19, #3308]
	add x10, x22, #2
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	add x13, x23, #0
	lsl x13, x13, #4
	add x12, x12, x13
	add x12, x12, #16
	movz x9, #1, lsl #0
	and x9, x26, x9
	cbz x9, 27f
	ldr q16, [x19, #3440]
	str q16, [x19, #3456]
	ldr q16, [x12, #0]
	str q16, [x19, #3440]
	b 28f
27:
	ldr q16, [x12, #0]
	str q16, [x19, #3456]
28:
	lsr x26, x26, #1
	add x10, x23, #1
	rev w9, w10
	str w9, [x19, #3432]
	rev w9, w26
	str w9, [x19, #3436]
	add x10, x22, #3
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	movz x13, #208, lsl #0
	mul x12, x10, x13
	add x12, x12, x21
	add x13, x23, #0
	lsl x13, x13, #4
	add x12, x12, x13
	add x12, x12, #16
	movz x9, #1, lsl #0
	and x9, x27, x9
	cbz x9, 29f
	ldr q16, [x19, #3568]
	str q16, [x19, #3584]
	ldr q16, [x12, #0]
	str q16, [x19, #3568]
	b 210f
29:
	ldr q16, [x12, #0]
	str q16, [x19, #3584]
210:
	lsr x27, x27, #1
	add x10, x23, #1
	rev w9, w10
	str w9, [x19, #3560]
	rev w9, w27
	str w9, [x19, #3564]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #80, lsl #0
	add x3, x0, #48
	add x4, x19, #0
	ldr x16, [sp, #40]
	blr x16
	add x23, x23, #1
	sub x9, x23, #12
	cbnz x9, 22b
	add x10, x22, #0
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x11, x10, #0
	lsl x11, x11, #4
	add x11, x11, x19
	ldr q16, [x19, #3184]
	str q16, [x11, #3696]
	add x10, x22, #1
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x11, x10, #0
	lsl x11, x11, #4
	add x11, x11, x19
	ldr q16, [x19, #3312]
	str q16, [x11, #3696]
	add x10, x22, #2
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x11, x10, #0
	lsl x11, x11, #4
	add x11, x11, x19
	ldr q16, [x19, #3440]
	str q16, [x11, #3696]
	add x10, x22, #3
	movz x13, #13, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #13
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x11, x10, #0
	lsl x11, x11, #4
	add x11, x11, x19
	ldr q16, [x19, #3568]
	str q16, [x11, #3696]
	add x22, x22, #4
	sub x9, x22, #14
	lsr x9, x9, #63
	cbnz x9, 21b
	movz w9, #1024, lsl #16
	str w9, [x19, #3680]
	rev w9, w20
	str w9, [x19, #3684]
	movz w9, #0, lsl #16
	str w9, [x19, #3688]
	movz w9, #0, lsl #16
	str w9, [x19, #3692]
	add x0, x19, #3648
	movz x1, #2208, lsl #0
	movz x2, #272, lsl #0
	add x3, x0, #48
	add x4, x19, #0
	ldr x16, [sp, #40]
	blr x16
	ldr q16, [x19, #3696]
	str q16, [x19, #1984]
	ldr x20, [x19, #1288]
	ldr x21, [x19, #1296]
	ldr x22, [x19, #1304]
	ldr x23, [x19, #1312]
	ldr x24, [x19, #1320]
	ldr x25, [x19, #1328]
	ldr x26, [x19, #1336]
	ldr x27, [x19, #1344]
	ldr x30, [x19, #1352]
	ldr x19, [x19, #1280]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
