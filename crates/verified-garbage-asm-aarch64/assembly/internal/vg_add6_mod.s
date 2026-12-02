// The functions of `src/internal/vg_add6_mod.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_add6_mod:
	movz x7, #0, lsl #0
	ldr x8, [x22, #0]
	ldr x9, [x22, #8]
	ldr x10, [x22, #16]
	ldr x11, [x22, #24]
	ldr x12, [x22, #32]
	ldr x13, [x22, #40]
	ldr x2, [x23, #0]
	adds x8, x8, x2
	ldr x2, [x23, #8]
	adcs x9, x9, x2
	ldr x2, [x23, #16]
	adcs x10, x10, x2
	ldr x2, [x23, #24]
	adcs x11, x11, x2
	ldr x2, [x23, #32]
	adcs x12, x12, x2
	ldr x2, [x23, #40]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	ldr x2, [x0, #96]
	sbcs x6, x12, x2
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x21, #0]
	str x9, [x21, #8]
	str x10, [x21, #16]
	str x11, [x21, #24]
	str x12, [x21, #32]
	str x13, [x21, #40]
	ret
	.p2align 6
