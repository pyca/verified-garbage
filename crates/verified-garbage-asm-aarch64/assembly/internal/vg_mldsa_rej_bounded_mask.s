// The functions of `src/internal/vg_mldsa_rej_bounded_mask.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_mask:
	ldr x4, [x19, #7904]
	sub x4, x4, #1
	lsr x4, x4, #63
	movz x6, #0, lsl #0
	sub w4, w6, w4
	dup v0.4s, w4
	add x3, x21, #0
	movz x5, #64, lsl #0
20:
	ldr q1, [x3, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x3, #0]
	add x3, x3, #16
	sub x5, x5, #1
	cbnz x5, 20b
	ldr x4, [x19, #7912]
	sub x4, x4, #1
	lsr x4, x4, #63
	movz x6, #0, lsl #0
	sub w4, w6, w4
	dup v0.4s, w4
	add x3, x21, #1024
	movz x5, #64, lsl #0
21:
	ldr q1, [x3, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x3, #0]
	add x3, x3, #16
	sub x5, x5, #1
	cbnz x5, 21b
	ldr x4, [x19, #7920]
	sub x4, x4, #1
	lsr x4, x4, #63
	movz x6, #0, lsl #0
	sub w4, w6, w4
	dup v0.4s, w4
	add x3, x21, #2048
	movz x5, #64, lsl #0
22:
	ldr q1, [x3, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x3, #0]
	add x3, x3, #16
	sub x5, x5, #1
	cbnz x5, 22b
	ldr x4, [x19, #7928]
	sub x4, x4, #1
	lsr x4, x4, #63
	movz x6, #0, lsl #0
	sub w4, w6, w4
	dup v0.4s, w4
	add x3, x21, #3072
	movz x5, #64, lsl #0
23:
	ldr q1, [x3, #0]
	and v1.16b, v1.16b, v0.16b
	str q1, [x3, #0]
	add x3, x3, #16
	sub x5, x5, #1
	cbnz x5, 23b
	ret
	.p2align 6
