// The functions of `src/internal/vg_slhdsa_shake_256s_keygen_body.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen_body:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x3, #1536]
	str x20, [x3, #1544]
	str x21, [x3, #1552]
	str x22, [x3, #1560]
	str x23, [x3, #1568]
	str x24, [x3, #1576]
	str x25, [x3, #1584]
	str x30, [x3, #1592]
	add x19, x3, #0
	add x20, x1, #0
	add x21, x2, #0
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
	movz x10, #7, lsl #0
	movz x11, #0, lsl #0
	rev x12, x11
	rev w13, w10
	str x13, [x19, #3168]
	str x12, [x19, #3176]
	str x13, [x19, #3680]
	str x12, [x19, #3688]
	str x13, [x19, #3296]
	str x12, [x19, #3304]
	str x13, [x19, #5888]
	str x12, [x19, #5896]
	str x13, [x19, #3424]
	str x12, [x19, #3432]
	str x13, [x19, #8096]
	str x12, [x19, #8104]
	str x13, [x19, #3552]
	str x12, [x19, #3560]
	str x13, [x19, #10304]
	str x12, [x19, #10312]
	add x0, x19, #0
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movz x2, #30144, lsl #0
	add x2, x19, x2
	bl {vg_slhdsa_shake_xmss_256s_shared}
	ldr q16, [x19, #1984]
	str q16, [x19, #1760]
	ldr q16, [x19, #2000]
	str q16, [x19, #1776]
	ldr q16, [x19, #1664]
	str q16, [x20, #0]
	ldr q16, [x19, #1680]
	str q16, [x20, #16]
	ldr q16, [x19, #1696]
	str q16, [x20, #32]
	ldr q16, [x19, #1712]
	str q16, [x20, #48]
	ldr q16, [x19, #1728]
	str q16, [x20, #64]
	ldr q16, [x19, #1744]
	str q16, [x20, #80]
	ldr q16, [x19, #1760]
	str q16, [x20, #96]
	ldr q16, [x19, #1776]
	str q16, [x20, #112]
	ldr q16, [x19, #1728]
	str q16, [x21, #0]
	ldr q16, [x19, #1744]
	str q16, [x21, #16]
	ldr q16, [x19, #1760]
	str q16, [x21, #32]
	ldr q16, [x19, #1776]
	str q16, [x21, #48]
	ldr x20, [x19, #1544]
	ldr x21, [x19, #1552]
	ldr x22, [x19, #1560]
	ldr x23, [x19, #1568]
	ldr x24, [x19, #1576]
	ldr x25, [x19, #1584]
	ldr x30, [x19, #1592]
	ldr x19, [x19, #1536]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
