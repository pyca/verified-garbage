// The functions of `src/internal/vg_mldsa_hint_bit_pack.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_hint_bit_pack:
	add x2, x3, x4
	sub x2, x2, #48
	movi v0.2d, #0
	stp q0, q0, [x3, #0]
	str q0, [x3, #32]
	stp q0, q0, [x2, #0]
	str q0, [x2, #32]
	lsr x12, x1, #8
	add x5, x3, #0
	movz x9, #0, lsl #0
	movz x6, #4369, lsl #0
	movk x6, #4369, lsl #16
	movk x6, #4369, lsl #32
	movk x6, #4369, lsl #48
20:
	movz x7, #0, lsl #0
21:
	movi v0.2d, #0
	ldp q1, q2, [x0, #0]
	ldp q3, q4, [x0, #32]
	cmhi v1.4s, v1.4s, v0.4s
	cmhi v2.4s, v2.4s, v0.4s
	cmhi v3.4s, v3.4s, v0.4s
	cmhi v4.4s, v4.4s, v0.4s
	uzp1 v1.16b, v1.16b, v2.16b
	uzp1 v3.16b, v3.16b, v4.16b
	uzp1 v1.16b, v1.16b, v3.16b
	ushr v1.8h, v1.8h, #4
	uzp1 v1.16b, v1.16b, v1.16b
	umov x8, v1.d[0]
	and x8, x8, x6
22:
	rbit x10, x8
	clz x10, x10
	lsr x15, x10, #2
	add x15, x15, x7
	strb w15, [x5, #0]
	lsr x10, x10, #6
	sub x5, x5, x10
	add x5, x5, #1
	sub x10, x8, #1
	and x8, x10, x8
	cbnz x8, 22b
	add x0, x0, #64
	add x7, x7, #16
	sub x10, x7, #256
	cbnz x10, 21b
	sub x10, x5, x3
	extr x9, x10, x9, #8
	sub x12, x12, #1
	cbnz x12, 20b
	movz x15, #0, lsl #0
	strb w15, [x5, #0]
	ldr x10, [x2, #40]
	orr x10, x9, x10
	str x10, [x2, #40]
	ret
	.p2align 6
