// The functions of `src/internal/vg_p521_add_mod_p.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_add_mod_p:
	ldr x8, [x3, #0]
	ldr x9, [x3, #8]
	ldr x10, [x3, #16]
	ldr x11, [x3, #24]
	ldr x12, [x3, #32]
	ldr x13, [x3, #40]
	ldr x14, [x3, #48]
	ldr x15, [x3, #56]
	ldr x21, [x3, #64]
	movz x7, #0, lsl #0
	ldr x2, [x4, #0]
	adds x8, x8, x2
	ldr x2, [x4, #8]
	adcs x9, x9, x2
	ldr x2, [x4, #16]
	adcs x10, x10, x2
	ldr x2, [x4, #24]
	adcs x11, x11, x2
	ldr x2, [x4, #32]
	adcs x12, x12, x2
	ldr x2, [x4, #40]
	adcs x13, x13, x2
	ldr x2, [x4, #48]
	adcs x14, x14, x2
	ldr x2, [x4, #56]
	adcs x15, x15, x2
	ldr x2, [x4, #64]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x5, #0]
	str x9, [x5, #8]
	str x10, [x5, #16]
	str x11, [x5, #24]
	str x12, [x5, #32]
	str x13, [x5, #40]
	str x14, [x5, #48]
	str x15, [x5, #56]
	str x21, [x5, #64]
	ret
	.p2align 6
