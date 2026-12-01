// The functions of `src/internal/vg_hmac_keys_32_64.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_keys_32_64:
	movz x14, #13878, lsl #0
	movk x14, #13878, lsl #16
	movk x14, #13878, lsl #32
	movk x14, #13878, lsl #48
	str x14, [x19, #32]
	str x14, [x19, #40]
	str x14, [x19, #48]
	str x14, [x19, #56]
	str x14, [x19, #64]
	str x14, [x19, #72]
	str x14, [x19, #80]
	str x14, [x19, #88]
	movz x10, #0, lsl #0
	cbz x24, 20f
21:
	add x13, x22, x10
	ldrb w9, [x13, #0]
	eor x9, x9, x14
	add x12, x19, x10
	strb w9, [x12, #32]
	add x10, x10, #1
	sub x11, x24, x10
	cbnz x11, 21b
20:
	movz x15, #27242, lsl #0
	movk x15, #27242, lsl #16
	movk x15, #27242, lsl #32
	movk x15, #27242, lsl #48
	ldr x9, [x19, #32]
	eor x9, x9, x15
	str x9, [x21, #32]
	ldr x9, [x19, #40]
	eor x9, x9, x15
	str x9, [x21, #40]
	ldr x9, [x19, #48]
	eor x9, x9, x15
	str x9, [x21, #48]
	ldr x9, [x19, #56]
	eor x9, x9, x15
	str x9, [x21, #56]
	ldr x9, [x19, #64]
	eor x9, x9, x15
	str x9, [x21, #64]
	ldr x9, [x19, #72]
	eor x9, x9, x15
	str x9, [x21, #72]
	ldr x9, [x19, #80]
	eor x9, x9, x15
	str x9, [x21, #80]
	ldr x9, [x19, #88]
	eor x9, x9, x15
	str x9, [x21, #88]
	add x1, x19, #32
	ret
	.p2align 6
