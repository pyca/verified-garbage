// The functions of `src/internal/vg_slhdsa_sha2_128s_sign_body.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_sign_body:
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
	str q16, [x19, #1696]
	ldr q16, [x0, #32]
	str q16, [x19, #1728]
	ldr q16, [x0, #48]
	str q16, [x19, #1760]
	movz x15, #13878, lsl #0
	movk x15, #13878, lsl #16
	movk x15, #13878, lsl #32
	movk x15, #13878, lsl #48
	ldr x9, [x19, #1696]
	eor x9, x9, x15
	str x9, [x19, #32576]
	ldr x9, [x19, #1704]
	eor x9, x9, x15
	str x9, [x19, #32584]
	str x15, [x19, #32592]
	str x15, [x19, #32600]
	str x15, [x19, #32608]
	str x15, [x19, #32616]
	str x15, [x19, #32624]
	str x15, [x19, #32632]
	movz x0, #32744, lsl #0
	add x0, x19, x0
	bl {vg_sha256_init}
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #0, lsl #0
	movz x2, #32576, lsl #0
	add x2, x19, x2
	movz x3, #64, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #64, lsl #0
	add x2, x24, #0
	movz x3, #16, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #80, lsl #0
	add x2, x19, #1632
	movz x3, #2, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #82, lsl #0
	add x2, x22, #0
	add x3, x23, #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	add x1, x23, #82
	add x2, x20, #0
	add x3, x21, #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	add x1, x23, #82
	add x1, x1, x21
	movz x2, #32640, lsl #0
	add x2, x19, x2
	movz x3, #32840, lsl #0
	add x3, x19, x3
	ldr x16, [sp, #56]
	blr x16
	movz x15, #23644, lsl #0
	movk x15, #23644, lsl #16
	movk x15, #23644, lsl #32
	movk x15, #23644, lsl #48
	ldr x9, [x19, #1696]
	eor x9, x9, x15
	str x9, [x19, #32576]
	ldr x9, [x19, #1704]
	eor x9, x9, x15
	str x9, [x19, #32584]
	str x15, [x19, #32592]
	str x15, [x19, #32600]
	str x15, [x19, #32608]
	str x15, [x19, #32616]
	str x15, [x19, #32624]
	str x15, [x19, #32632]
	movz x0, #32744, lsl #0
	add x0, x19, x0
	bl {vg_sha256_init}
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #0, lsl #0
	movz x2, #32576, lsl #0
	add x2, x19, x2
	movz x3, #64, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #64, lsl #0
	movz x2, #32640, lsl #0
	add x2, x19, x2
	movz x3, #32, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #96, lsl #0
	add x2, x25, #0
	movz x3, #32840, lsl #0
	add x3, x19, x3
	ldr x16, [sp, #56]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	bl {vg_sha256_init}
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #0, lsl #0
	add x2, x25, #0
	movz x3, #16, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #16, lsl #0
	add x2, x19, #1728
	movz x3, #16, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #32, lsl #0
	add x2, x19, #1760
	movz x3, #16, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #48, lsl #0
	add x2, x19, #1632
	movz x3, #2, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #50, lsl #0
	add x2, x22, #0
	add x3, x23, #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	add x1, x23, #50
	add x2, x20, #0
	add x3, x21, #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	add x1, x23, #50
	add x1, x1, x21
	movz x2, #32704, lsl #0
	add x2, x19, x2
	movz x3, #32840, lsl #0
	add x3, x19, x3
	ldr x16, [sp, #56]
	blr x16
	ldr q16, [x25, #0]
	str q16, [x19, #32672]
	ldr q16, [x19, #1728]
	str q16, [x19, #32688]
	movz x10, #32672, lsl #0
	add x10, x19, x10
	movz x9, #0, lsl #0
	str w9, [x10, #64]
	movz x0, #32744, lsl #0
	add x0, x19, x0
	bl {vg_sha256_init}
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #0, lsl #0
	movz x2, #32672, lsl #0
	add x2, x19, x2
	movz x3, #68, lsl #0
	movz x4, #32840, lsl #0
	add x4, x19, x4
	ldr x16, [sp, #48]
	blr x16
	movz x0, #32744, lsl #0
	add x0, x19, x0
	movz x1, #68, lsl #0
	add x2, x19, #1792
	movz x3, #32840, lsl #0
	add x3, x19, x3
	ldr x16, [sp, #56]
	blr x16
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
	add x9, x19, #1813
	ldr x10, [x9, #0]
	rev x10, x10
	lsr x10, x10, #8
	lsl x10, x10, #10
	lsr x10, x10, #10
	add x22, x10, #0
	add x9, x19, #1820
	ldr x10, [x9, #0]
	rev x10, x10
	lsr x10, x10, #48
	movz x11, #511, lsl #0
	and x23, x10, x11
	movz x10, #0, lsl #0
	rev x12, x22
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
	add x1, x25, #16
	add x2, x23, #0
	bl {vg_slhdsa_sha2_fors_128s_shared}
	movz x21, #0, lsl #0
	add x20, x25, #2928
22:
	rev x12, x22
	rev w13, w21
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
	add x1, x23, #0
	add x2, x20, #0
	bl {vg_slhdsa_sha2_xmss_128s_shared}
	add x20, x20, #704
	movz x11, #511, lsl #0
	and x23, x22, x11
	lsr x22, x22, #9
	add x21, x21, #1
	sub x9, x21, #7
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
