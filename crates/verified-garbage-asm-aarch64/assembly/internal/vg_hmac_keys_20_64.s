// The functions of `src/internal/vg_hmac_keys_20_64.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_keys_20_64:
	movz x14, #13878, lsl #0
	movk x14, #13878, lsl #16
	movk x14, #13878, lsl #32
	movk x14, #13878, lsl #48
	str w14, [x19, #20]
	str w14, [x19, #24]
	str w14, [x19, #28]
	str w14, [x19, #32]
	str w14, [x19, #36]
	str w14, [x19, #40]
	str w14, [x19, #44]
	str w14, [x19, #48]
	str w14, [x19, #52]
	str w14, [x19, #56]
	str w14, [x19, #60]
	str w14, [x19, #64]
	str w14, [x19, #68]
	str w14, [x19, #72]
	str w14, [x19, #76]
	str w14, [x19, #80]
	movz x10, #0, lsl #0
	cbz x24, 20f
21:
	add x13, x22, x10
	ldrb w9, [x13, #0]
	eor x9, x9, x14
	add x12, x19, x10
	strb w9, [x12, #20]
	add x10, x10, #1
	sub x11, x24, x10
	cbnz x11, 21b
20:
	movz x15, #27242, lsl #0
	movk x15, #27242, lsl #16
	movk x15, #27242, lsl #32
	movk x15, #27242, lsl #48
	ldr w9, [x19, #20]
	eor x9, x9, x15
	str w9, [x21, #20]
	ldr w9, [x19, #24]
	eor x9, x9, x15
	str w9, [x21, #24]
	ldr w9, [x19, #28]
	eor x9, x9, x15
	str w9, [x21, #28]
	ldr w9, [x19, #32]
	eor x9, x9, x15
	str w9, [x21, #32]
	ldr w9, [x19, #36]
	eor x9, x9, x15
	str w9, [x21, #36]
	ldr w9, [x19, #40]
	eor x9, x9, x15
	str w9, [x21, #40]
	ldr w9, [x19, #44]
	eor x9, x9, x15
	str w9, [x21, #44]
	ldr w9, [x19, #48]
	eor x9, x9, x15
	str w9, [x21, #48]
	ldr w9, [x19, #52]
	eor x9, x9, x15
	str w9, [x21, #52]
	ldr w9, [x19, #56]
	eor x9, x9, x15
	str w9, [x21, #56]
	ldr w9, [x19, #60]
	eor x9, x9, x15
	str w9, [x21, #60]
	ldr w9, [x19, #64]
	eor x9, x9, x15
	str w9, [x21, #64]
	ldr w9, [x19, #68]
	eor x9, x9, x15
	str w9, [x21, #68]
	ldr w9, [x19, #72]
	eor x9, x9, x15
	str w9, [x21, #72]
	ldr w9, [x19, #76]
	eor x9, x9, x15
	str w9, [x21, #76]
	ldr w9, [x19, #80]
	eor x9, x9, x15
	str w9, [x21, #80]
	add x1, x19, #20
	ret
	.p2align 6
