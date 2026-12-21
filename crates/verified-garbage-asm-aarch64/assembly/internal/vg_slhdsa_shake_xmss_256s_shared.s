// The functions of `src/internal/vg_slhdsa_shake_xmss_256s_shared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s_shared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1152]
	str x20, [x0, #1160]
	str x21, [x0, #1168]
	str x22, [x0, #1176]
	str x30, [x0, #1184]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x2, #0
	movz x12, #0, lsl #0
	movz x11, #15, lsl #0
	add x14, x19, #1984
	add x15, x19, #1856
	movz x13, #32, lsl #0
20:
	ldrb w9, [x14, #0]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x15, #0]
	strb w9, [x15, #1]
	add x12, x12, x10
	add x12, x12, x9
	add x14, x14, #1
	add x15, x15, #2
	sub x13, x13, #1
	cbnz x13, 20b
	movz x13, #960, lsl #0
	sub x13, x13, x12
	lsr x10, x13, #8
	and x10, x10, x11
	strb w10, [x19, #1920]
	lsr x10, x13, #4
	and x10, x10, x11
	strb w10, [x19, #1921]
	and x10, x13, x11
	strb w10, [x19, #1922]
	movz x22, #0, lsl #0
21:
	add x0, x19, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x21, #0
	bl {vg_slhdsa_shake_wots4_n32_shared}
	add x22, x22, #4
	sub x9, x22, #256
	cbnz x9, 21b
	add x10, x21, #2144
	movi v16.2d, #0
	str q16, [x10, #0]
	str q16, [x10, #16]
	str q16, [x10, #32]
	str q16, [x10, #48]
	str q16, [x10, #64]
	str q16, [x10, #80]
	str q16, [x10, #96]
	str q16, [x10, #112]
	str q16, [x10, #128]
	str q16, [x10, #144]
	str q16, [x10, #160]
	str q16, [x10, #176]
	str q16, [x10, #192]
	str q16, [x10, #208]
	str q16, [x10, #224]
	str q16, [x10, #240]
	movz x9, #0, lsl #0
	str x9, [x19, #1496]
	movz x9, #0, lsl #0
	str x9, [x19, #1504]
	movz x9, #2, lsl #0
	str x9, [x19, #1512]
	movz x9, #0, lsl #0
	str x9, [x19, #1520]
	add x0, x19, #0
	movz x1, #12480, lsl #0
	add x1, x19, x1
	movz x2, #256, lsl #0
	movz x3, #0, lsl #0
	add x4, x10, #0
	add x5, x20, #0
	bl {vg_slhdsa_shake_levels_n32_shared}
	ldr q16, [x19, #12480]
	str q16, [x19, #1984]
	ldr q16, [x19, #12496]
	str q16, [x19, #2000]
	ldr x20, [x19, #1160]
	ldr x21, [x19, #1168]
	ldr x22, [x19, #1176]
	ldr x30, [x19, #1184]
	ldr x19, [x19, #1152]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
