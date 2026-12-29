// The functions of `src/internal/vg_slhdsa_lanes_n32.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_lanes_n32:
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
	ret
	.p2align 6
