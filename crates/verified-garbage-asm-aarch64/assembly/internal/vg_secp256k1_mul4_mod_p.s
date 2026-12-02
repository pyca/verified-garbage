// The functions of `src/internal/vg_secp256k1_mul4_mod_p.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_mul4_mod_p:
	movz x7, #0, lsl #0
	ldr x4, [x15, #0]
	ldr x5, [x15, #8]
	ldr x16, [x15, #16]
	ldr x17, [x15, #24]
	movz x6, #13617, lsl #0
	movk x6, #53797, lsl #16
	movk x6, #2333, lsl #32
	movk x6, #55352, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x14, #0]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	movz x3, #977, lsl #0
	movk x3, #1, lsl #32
	umulh x2, x1, x3
	adds x12, x12, x1
	adcs x13, x13, x7
	subs x9, x9, x2
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	movz x8, #0, lsl #0
	ldr x1, [x14, #8]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x8, x8, x7
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	mul x1, x9, x6
	movz x3, #977, lsl #0
	movk x3, #1, lsl #32
	umulh x2, x1, x3
	adds x13, x13, x1
	adcs x8, x8, x7
	subs x10, x10, x2
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	movz x9, #0, lsl #0
	ldr x1, [x14, #16]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	mul x1, x10, x6
	movz x3, #977, lsl #0
	movk x3, #1, lsl #32
	umulh x2, x1, x3
	adds x8, x8, x1
	adcs x9, x9, x7
	subs x11, x11, x2
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	movz x10, #0, lsl #0
	ldr x1, [x14, #24]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	mul x1, x11, x6
	movz x3, #977, lsl #0
	movk x3, #1, lsl #32
	umulh x2, x1, x3
	adds x9, x9, x1
	adcs x10, x10, x7
	subs x12, x12, x2
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	movz x11, #0, lsl #0
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	ret
	.p2align 6
