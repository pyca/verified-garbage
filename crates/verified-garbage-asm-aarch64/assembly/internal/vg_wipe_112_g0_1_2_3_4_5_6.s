// The functions of `src/internal/vg_wipe_112_g0_1_2_3_4_5_6.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_wipe_112_g0_1_2_3_4_5_6:
	sub sp, sp, #112
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	stp q31, q31, [x9, #64]
	str q31, [x9, #96]
	add sp, sp, #112
	ret
	.p2align 6
