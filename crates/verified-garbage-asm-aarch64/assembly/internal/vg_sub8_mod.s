// The functions of `src/internal/vg_sub8_mod.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sub8_mod:
	movz x7, #0, lsl #0
	ldr x8, [x25, #0]
	ldr x9, [x25, #8]
	ldr x10, [x25, #16]
	ldr x11, [x25, #24]
	ldr x12, [x25, #32]
	ldr x13, [x25, #40]
	ldr x14, [x25, #48]
	ldr x15, [x25, #56]
	ldr x2, [x24, #0]
	subs x8, x8, x2
	ldr x2, [x24, #8]
	sbcs x9, x9, x2
	ldr x2, [x24, #16]
	sbcs x10, x10, x2
	ldr x2, [x24, #24]
	sbcs x11, x11, x2
	ldr x2, [x24, #32]
	sbcs x12, x12, x2
	ldr x2, [x24, #40]
	sbcs x13, x13, x2
	ldr x2, [x24, #48]
	sbcs x14, x14, x2
	ldr x2, [x24, #56]
	sbcs x15, x15, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x23, #0]
	str x9, [x23, #8]
	str x10, [x23, #16]
	str x11, [x23, #24]
	str x12, [x23, #32]
	str x13, [x23, #40]
	str x14, [x23, #48]
	str x15, [x23, #56]
	ret
	.p2align 6
