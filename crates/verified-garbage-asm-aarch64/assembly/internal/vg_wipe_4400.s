// The functions of `src/internal/vg_wipe_4400.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_4400:
	sub sp, sp, #320
	ldr xzr, [sp]
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #68, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	add sp, sp, #320
	ret
	.p2align 6
