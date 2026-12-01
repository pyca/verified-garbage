// The functions of `src/internal/vg_hmac_keys_64_128.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_keys_64_128:
	movz x14, #13878, lsl #0
	movk x14, #13878, lsl #16
	movk x14, #13878, lsl #32
	movk x14, #13878, lsl #48
	str x14, [x19, #64]
	str x14, [x19, #72]
	str x14, [x19, #80]
	str x14, [x19, #88]
	str x14, [x19, #96]
	str x14, [x19, #104]
	str x14, [x19, #112]
	str x14, [x19, #120]
	str x14, [x19, #128]
	str x14, [x19, #136]
	str x14, [x19, #144]
	str x14, [x19, #152]
	str x14, [x19, #160]
	str x14, [x19, #168]
	str x14, [x19, #176]
	str x14, [x19, #184]
	movz x10, #0, lsl #0
	cbz x24, 20f
21:
	add x13, x22, x10
	ldrb w9, [x13, #0]
	eor x9, x9, x14
	add x12, x19, x10
	strb w9, [x12, #64]
	add x10, x10, #1
	sub x11, x24, x10
	cbnz x11, 21b
20:
	movz x15, #27242, lsl #0
	movk x15, #27242, lsl #16
	movk x15, #27242, lsl #32
	movk x15, #27242, lsl #48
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
	ldr x9, [x19, #96]
	eor x9, x9, x15
	str x9, [x21, #96]
	ldr x9, [x19, #104]
	eor x9, x9, x15
	str x9, [x21, #104]
	ldr x9, [x19, #112]
	eor x9, x9, x15
	str x9, [x21, #112]
	ldr x9, [x19, #120]
	eor x9, x9, x15
	str x9, [x21, #120]
	ldr x9, [x19, #128]
	eor x9, x9, x15
	str x9, [x21, #128]
	ldr x9, [x19, #136]
	eor x9, x9, x15
	str x9, [x21, #136]
	ldr x9, [x19, #144]
	eor x9, x9, x15
	str x9, [x21, #144]
	ldr x9, [x19, #152]
	eor x9, x9, x15
	str x9, [x21, #152]
	ldr x9, [x19, #160]
	eor x9, x9, x15
	str x9, [x21, #160]
	ldr x9, [x19, #168]
	eor x9, x9, x15
	str x9, [x21, #168]
	ldr x9, [x19, #176]
	eor x9, x9, x15
	str x9, [x21, #176]
	ldr x9, [x19, #184]
	eor x9, x9, x15
	str x9, [x21, #184]
	add x1, x19, #64
	ret
	.p2align 6
