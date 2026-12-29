// The functions of `src/internal/vg_slhdsa_lanes_n16.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_lanes_n16:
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
	ret
	.p2align 6
