// The functions of `src/internal/vg_rsa_keygen_gcd_is_one.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_gcd_is_one:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
20:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 20b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
21:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 21b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #248]
	and x15, x15, x3
	str x15, [x0, #248]
	ret
	.p2align 6
