// The functions of `src/internal/vg_slhdsa_sha2_128s_keygen_body.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_body:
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
	str q16, [x19, #1696]
	ldr q16, [x0, #32]
	str q16, [x19, #1728]
	ldr q16, [x19, #1728]
	str q16, [x19, #3136]
	ldr q16, [x19, #1728]
	str q16, [x19, #3648]
	ldr q16, [x19, #1728]
	str q16, [x19, #3264]
	ldr q16, [x19, #1728]
	str q16, [x19, #5856]
	ldr q16, [x19, #1728]
	str q16, [x19, #3392]
	ldr q16, [x19, #1728]
	str q16, [x19, #8064]
	ldr q16, [x19, #1728]
	str q16, [x19, #3520]
	ldr q16, [x19, #1728]
	str q16, [x19, #10272]
	movz x10, #6, lsl #0
	movz x11, #0, lsl #0
	rev x12, x11
	rev w13, w10
	movz x14, #0, lsl #0
	str w13, [x19, #3152]
	str w14, [x19, #3156]
	str x12, [x19, #3160]
	str w13, [x19, #3664]
	str w14, [x19, #3668]
	str x12, [x19, #3672]
	str w13, [x19, #3280]
	str w14, [x19, #3284]
	str x12, [x19, #3288]
	str w13, [x19, #5872]
	str w14, [x19, #5876]
	str x12, [x19, #5880]
	str w13, [x19, #3408]
	str w14, [x19, #3412]
	str x12, [x19, #3416]
	str w13, [x19, #8080]
	str w14, [x19, #8084]
	str x12, [x19, #8088]
	str w13, [x19, #3536]
	str w14, [x19, #3540]
	str x12, [x19, #3544]
	str w13, [x19, #10288]
	str w14, [x19, #10292]
	str x12, [x19, #10296]
	add x0, x19, #0
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movz x2, #30144, lsl #0
	add x2, x19, x2
	str x0, [x19, #3104]
	str x1, [x19, #3112]
	str x2, [x19, #3120]
	ldr x9, [x19, #1728]
	str x9, [x19, #640]
	ldr x9, [x19, #1736]
	str x9, [x19, #648]
	movz x9, #0, lsl #0
	str x9, [x19, #656]
	str x9, [x19, #664]
	str x9, [x19, #672]
	str x9, [x19, #680]
	str x9, [x19, #688]
	str x9, [x19, #696]
	movz x9, #58983, lsl #0
	movk x9, #27145, lsl #16
	movk x9, #44677, lsl #32
	movk x9, #47975, lsl #48
	str x9, [x19, #3072]
	movz x9, #62322, lsl #0
	movk x9, #15470, lsl #16
	movk x9, #62778, lsl #32
	movk x9, #42319, lsl #48
	str x9, [x19, #3080]
	movz x9, #21119, lsl #0
	movk x9, #20750, lsl #16
	movk x9, #26764, lsl #32
	movk x9, #39685, lsl #48
	str x9, [x19, #3088]
	movz x9, #55723, lsl #0
	movk x9, #8067, lsl #16
	movk x9, #52505, lsl #32
	movk x9, #23520, lsl #48
	str x9, [x19, #3096]
	add x0, x19, #3072
	add x1, x19, #640
	movz x2, #1, lsl #0
	add x3, x19, #768
	ldr x16, [sp, #40]
	blr x16
	ldr x0, [x19, #3104]
	ldr x1, [x19, #3112]
	ldr x2, [x19, #3120]
	bl {vg_slhdsa_sha2_xmss_128s_shared}
	ldr q16, [x19, #1984]
	str q16, [x19, #1760]
	ldr q16, [x19, #1664]
	str q16, [x20, #0]
	ldr q16, [x19, #1696]
	str q16, [x20, #16]
	ldr q16, [x19, #1728]
	str q16, [x20, #32]
	ldr q16, [x19, #1760]
	str q16, [x20, #48]
	ldr q16, [x19, #1728]
	str q16, [x21, #0]
	ldr q16, [x19, #1760]
	str q16, [x21, #16]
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
