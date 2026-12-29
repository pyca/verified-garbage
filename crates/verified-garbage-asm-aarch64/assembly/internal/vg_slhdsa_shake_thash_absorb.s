// The functions of `src/internal/vg_slhdsa_shake_thash_absorb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash_absorb:
	add x26, x19, #0
	movz x27, #17, lsl #0
	cbz x25, 20f
21:
	add x9, x20, x24
	ldr x9, [x9, #0]
	add x10, x21, x24
	ldr x10, [x10, #0]
	ldp x11, x12, [x26, #0]
	eor x11, x11, x9
	eor x12, x12, x10
	stp x11, x12, [x26, #0]
	add x9, x22, x24
	ldr x9, [x9, #0]
	add x10, x23, x24
	ldr x10, [x10, #0]
	ldp x11, x12, [x26, #400]
	eor x11, x11, x9
	eor x12, x12, x10
	stp x11, x12, [x26, #400]
	add x24, x24, #8
	add x26, x26, #16
	sub x25, x25, #8
	sub x27, x27, #1
	cbz x27, 22f
	add x9, x25, #0
	b 23f
22:
	movz x9, #0, lsl #0
23:
	cbnz x9, 21b
20:
	cbz x27, 24f
	movz x10, #31, lsl #0
	ldr x9, [x26, #0]
	eor x9, x9, x10
	str x9, [x26, #0]
	ldr x9, [x26, #8]
	eor x9, x9, x10
	str x9, [x26, #8]
	ldr x9, [x26, #400]
	eor x9, x9, x10
	str x9, [x26, #400]
	ldr x9, [x26, #408]
	eor x9, x9, x10
	str x9, [x26, #408]
	movz x10, #32768, lsl #48
	ldr x9, [x19, #256]
	eor x9, x9, x10
	str x9, [x19, #256]
	ldr x9, [x19, #264]
	eor x9, x9, x10
	str x9, [x19, #264]
	ldr x9, [x19, #656]
	eor x9, x9, x10
	str x9, [x19, #656]
	ldr x9, [x19, #664]
	eor x9, x9, x10
	str x9, [x19, #664]
24:
	add x1, x19, #400
	add x1, x1, #400
	add x0, x19, #0
	ret
	.p2align 6
