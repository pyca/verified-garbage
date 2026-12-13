// The functions of `src/internal/vg_ecw_init.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecw_init:
	movz x10, #3, lsl #0
	mul x10, x3, x10
	add x10, x10, #1
	lsr x10, x10, #1
	lsl x12, x10, #4
	movz x13, #360, lsl #0
	mul x13, x3, x13
	add x13, x13, #79
	lsr x13, x13, #4
	lsl x13, x13, #4
	add x13, x0, x13
	add x11, x3, #1
	lsr x11, x11, #1
	lsl x14, x3, #3
	movz x9, #24, lsl #0
	mul x9, x3, x9
	add x5, x0, x9
	add x5, x5, #64
	movz x9, #40, lsl #0
	mul x9, x3, x9
	add x6, x0, x9
	add x6, x6, #64
	movz x9, #112, lsl #0
	mul x9, x3, x9
	add x7, x0, x9
	add x7, x7, #64
	movz x9, #120, lsl #0
	mul x9, x3, x9
	add x8, x0, x9
	add x8, x8, #64
	add x15, x13, x14
	add x16, x15, x14
	add x1, x13, #0
	add x2, x5, #0
	add x4, x11, #0
20:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 20b
	add x1, x15, #0
	add x2, x6, #0
	add x4, x11, #0
21:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 21b
	add x1, x16, #0
	add x2, x5, #0
	add x4, x11, #0
22:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 22b
	add x13, x13, x12
	add x15, x15, x12
	add x16, x16, x12
	add x1, x13, #0
	add x2, x7, #0
	add x4, x11, #0
23:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 23b
	add x1, x15, #0
	add x2, x8, #0
	add x4, x11, #0
24:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 24b
	add x1, x16, #0
	add x2, x6, #0
	add x4, x11, #0
25:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 25b
	movz x9, #160, lsl #0
	mul x9, x3, x9
	add x5, x0, x9
	add x5, x5, #64
	movz x9, #112, lsl #0
	mul x9, x3, x9
	add x6, x0, x9
	add x6, x6, #64
	add x1, x5, #0
	add x2, x13, #0
	add x4, x10, #0
26:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 26b
	add x1, x6, #0
	add x2, x13, #0
	add x4, x10, #0
27:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 27b
	ret
	.p2align 6
