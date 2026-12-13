// The functions of `src/internal/vg_ecw_store.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecw_store:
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
	movz x9, #112, lsl #0
	mul x9, x3, x9
	add x6, x0, x9
	add x6, x6, #64
	movz x5, #16, lsl #0
	sub x5, x5, x19
	mul x5, x5, x12
	add x13, x13, x5
	add x1, x13, #0
	add x2, x6, #0
	add x4, x10, #0
20:
	ldr q0, [x2, #0]
	str q0, [x1, #0]
	add x1, x1, #16
	add x2, x2, #16
	sub x4, x4, #1
	cbnz x4, 20b
	ret
	.p2align 6
