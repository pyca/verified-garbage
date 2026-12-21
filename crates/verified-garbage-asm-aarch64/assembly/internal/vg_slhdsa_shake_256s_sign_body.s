// The functions of `src/internal/vg_slhdsa_shake_256s_sign_body.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_sign_body:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	lsr x9, x4, #8
	cbnz x9, 20f
	str x19, [x7, #1536]
	str x20, [x7, #1544]
	str x21, [x7, #1552]
	str x22, [x7, #1560]
	str x23, [x7, #1568]
	str x24, [x7, #1576]
	str x25, [x7, #1584]
	str x30, [x7, #1592]
	add x19, x7, #0
	add x20, x1, #0
	add x21, x2, #0
	add x22, x3, #0
	add x23, x4, #0
	add x24, x5, #0
	add x25, x6, #0
	movz x9, #0, lsl #0
	strb w9, [x19, #1632]
	strb w23, [x19, #1633]
	ldr q16, [x0, #0]
	str q16, [x19, #1664]
	ldr q16, [x0, #16]
	str q16, [x19, #1680]
	ldr q16, [x0, #32]
	str q16, [x19, #1696]
	ldr q16, [x0, #48]
	str q16, [x19, #1712]
	ldr q16, [x0, #64]
	str q16, [x19, #1728]
	ldr q16, [x0, #80]
	str q16, [x19, #1744]
	ldr q16, [x0, #96]
	str q16, [x19, #1760]
	ldr q16, [x0, #112]
	str q16, [x19, #1776]
	add x9, x19, #2368
	movi v16.2d, #0
	str q16, [x9, #0]
	str q16, [x9, #16]
	str q16, [x9, #32]
	str q16, [x9, #48]
	str q16, [x9, #64]
	str q16, [x9, #80]
	str q16, [x9, #96]
	str q16, [x9, #112]
	str q16, [x9, #128]
	str q16, [x9, #144]
	str q16, [x9, #160]
	str q16, [x9, #176]
	movz x14, #0, lsl #0
	str x14, [x9, #192]
	movz x2, #0, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1696
	movz x4, #32, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	movz x2, #32, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x24, #0
	movz x4, #32, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	movz x2, #64, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1632
	movz x4, #2, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x22, #0
	add x4, x23, #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x20, #0
	add x4, x21, #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	movz x3, #31, lsl #0
	add x4, x19, #2568
	ldr x16, [sp, #48]
	blr x16
	movz x2, #0, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x25, #0
	movz x4, #32, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #56]
	blr x16
	add x9, x19, #2368
	movi v16.2d, #0
	str q16, [x9, #0]
	str q16, [x9, #16]
	str q16, [x9, #32]
	str q16, [x9, #48]
	str q16, [x9, #64]
	str q16, [x9, #80]
	str q16, [x9, #96]
	str q16, [x9, #112]
	str q16, [x9, #128]
	str q16, [x9, #144]
	str q16, [x9, #160]
	str q16, [x9, #176]
	movz x14, #0, lsl #0
	str x14, [x9, #192]
	movz x2, #0, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x25, #0
	movz x4, #32, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	movz x2, #32, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1728
	movz x4, #32, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	movz x2, #64, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1760
	movz x4, #32, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	movz x2, #96, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1632
	movz x4, #2, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x22, #0
	add x4, x23, #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x20, #0
	add x4, x21, #0
	add x5, x19, #2568
	ldr x16, [sp, #40]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	movz x3, #31, lsl #0
	add x4, x19, #2568
	ldr x16, [sp, #48]
	blr x16
	movz x2, #0, lsl #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1792
	movz x4, #47, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #56]
	blr x16
	ldr q16, [x19, #1728]
	str q16, [x19, #3136]
	ldr q16, [x19, #1744]
	str q16, [x19, #3152]
	ldr q16, [x19, #1728]
	str q16, [x19, #3648]
	ldr q16, [x19, #1744]
	str q16, [x19, #3664]
	ldr q16, [x19, #1728]
	str q16, [x19, #3264]
	ldr q16, [x19, #1744]
	str q16, [x19, #3280]
	ldr q16, [x19, #1728]
	str q16, [x19, #5856]
	ldr q16, [x19, #1744]
	str q16, [x19, #5872]
	ldr q16, [x19, #1728]
	str q16, [x19, #3392]
	ldr q16, [x19, #1744]
	str q16, [x19, #3408]
	ldr q16, [x19, #1728]
	str q16, [x19, #8064]
	ldr q16, [x19, #1744]
	str q16, [x19, #8080]
	ldr q16, [x19, #1728]
	str q16, [x19, #3520]
	ldr q16, [x19, #1744]
	str q16, [x19, #3536]
	ldr q16, [x19, #1728]
	str q16, [x19, #10272]
	ldr q16, [x19, #1744]
	str q16, [x19, #10288]
	add x9, x19, #1831
	ldr x10, [x9, #0]
	rev x10, x10
	lsr x10, x10, #8
	lsl x10, x10, #8
	lsr x10, x10, #8
	add x22, x10, #0
	add x9, x19, #1838
	ldr x10, [x9, #0]
	rev x10, x10
	lsr x10, x10, #56
	movz x11, #255, lsl #0
	and x23, x10, x11
	movz x10, #0, lsl #0
	rev x12, x22
	rev w13, w10
	movz x14, #0, lsl #0
	str w13, [x19, #3168]
	str w14, [x19, #3172]
	str x12, [x19, #3176]
	str w13, [x19, #3680]
	str w14, [x19, #3684]
	str x12, [x19, #3688]
	str w13, [x19, #3296]
	str w14, [x19, #3300]
	str x12, [x19, #3304]
	str w13, [x19, #5888]
	str w14, [x19, #5892]
	str x12, [x19, #5896]
	str w13, [x19, #3424]
	str w14, [x19, #3428]
	str x12, [x19, #3432]
	str w13, [x19, #8096]
	str w14, [x19, #8100]
	str x12, [x19, #8104]
	str w13, [x19, #3552]
	str w14, [x19, #3556]
	str x12, [x19, #3560]
	str w13, [x19, #10304]
	str w14, [x19, #10308]
	str x12, [x19, #10312]
	add x0, x19, #0
	add x1, x25, #32
	add x2, x23, #0
	bl {vg_slhdsa_shake_fors_256s_shared}
	movz x21, #0, lsl #0
	movz x20, #10592, lsl #0
	add x20, x25, x20
22:
	rev x12, x22
	rev w13, w21
	movz x14, #0, lsl #0
	str w13, [x19, #3168]
	str w14, [x19, #3172]
	str x12, [x19, #3176]
	str w13, [x19, #3680]
	str w14, [x19, #3684]
	str x12, [x19, #3688]
	str w13, [x19, #3296]
	str w14, [x19, #3300]
	str x12, [x19, #3304]
	str w13, [x19, #5888]
	str w14, [x19, #5892]
	str x12, [x19, #5896]
	str w13, [x19, #3424]
	str w14, [x19, #3428]
	str x12, [x19, #3432]
	str w13, [x19, #8096]
	str w14, [x19, #8100]
	str x12, [x19, #8104]
	str w13, [x19, #3552]
	str w14, [x19, #3556]
	str x12, [x19, #3560]
	str w13, [x19, #10304]
	str w14, [x19, #10308]
	str x12, [x19, #10312]
	add x0, x19, #0
	add x1, x23, #0
	add x2, x20, #0
	bl {vg_slhdsa_shake_xmss_256s_shared}
	add x20, x20, #2400
	movz x11, #255, lsl #0
	and x23, x22, x11
	lsr x22, x22, #8
	add x21, x21, #1
	sub x9, x21, #8
	cbnz x9, 22b
	ldr x20, [x19, #1544]
	ldr x21, [x19, #1552]
	ldr x22, [x19, #1560]
	ldr x23, [x19, #1568]
	ldr x24, [x19, #1576]
	ldr x25, [x19, #1584]
	ldr x30, [x19, #1592]
	ldr x19, [x19, #1536]
	movz x0, #1, lsl #0
	b 21f
20:
	movz x0, #2, lsl #0
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
