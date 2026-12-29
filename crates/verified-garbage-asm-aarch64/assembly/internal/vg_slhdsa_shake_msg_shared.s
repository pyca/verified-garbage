// The functions of `src/internal/vg_slhdsa_shake_msg_shared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_msg_shared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x30, [x19, #3312]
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
	add x3, x19, #3216
	add x4, x10, #0
	add x5, x19, #2568
	ldr x16, [sp, #56]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x19, #1632
	movz x4, #2, lsl #0
	add x5, x19, #2568
	ldr x16, [sp, #56]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x22, #0
	add x4, x23, #0
	add x5, x19, #2568
	ldr x16, [sp, #56]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	add x3, x20, #0
	add x4, x21, #0
	add x5, x19, #2568
	ldr x16, [sp, #56]
	blr x16
	add x2, x0, #0
	add x0, x19, #2368
	movz x1, #136, lsl #0
	movz x3, #31, lsl #0
	add x4, x19, #2568
	ldr x16, [sp, #64]
	blr x16
	ldr x30, [x19, #3312]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
