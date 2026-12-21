// The functions of `src/internal/vg_pbkdf2_hmac_sha224_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha224_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #1600
	ldr xzr, [sp]
	add x7, sp, #0
	add x10, x4, #0
	add x4, x7, #0
	str x19, [x4, #832]
	str x20, [x4, #840]
	str x21, [x4, #848]
	str x22, [x4, #856]
	str x24, [x4, #864]
	str x30, [x4, #872]
	str x23, [x4, #880]
	add x23, x4, #0
	str x5, [x23, #888]
	sub w9, w10, #1
	str x9, [x23, #896]
	str x6, [x23, #904]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x2, #0
	add x22, x3, #0
	lsr x9, x20, #6
	cbz x9, 20f
	sub x9, x20, #64
	cbz x9, 22f
	add x0, x23, #1200
	bl {vg_sha224_init}
	add x0, x23, #1200
	movz x1, #0, lsl #0
	add x2, x19, #0
	add x3, x20, #0
	add x4, x23, #0
	ldr x16, [sp, #1616]
	blr x16
	add x0, x23, #1200
	add x1, x20, #0
	add x2, x23, #1352
	add x3, x23, #0
	ldr x16, [sp, #1624]
	blr x16
	add x2, x23, #1352
	movz x3, #28, lsl #0
	b 23f
22:
	add x2, x19, #0
	add x3, x20, #0
23:
	b 21f
20:
	add x2, x19, #0
	add x3, x20, #0
21:
	add x0, x23, #912
	add x1, x23, #1008
	add x4, x23, #0
	ldr x16, [sp, #1632]
	blr x16
	add x12, x23, #912
	add x13, x23, #1104
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	ldp x9, x10, [x12, #64]
	stp x9, x10, [x13, #64]
	ldp x9, x10, [x12, #80]
	stp x9, x10, [x13, #80]
	add x0, x23, #1104
	movz x1, #64, lsl #0
	add x2, x21, #0
	add x3, x22, #0
	add x4, x23, #0
	ldr x16, [sp, #1616]
	blr x16
	add x20, x22, #0
	ldr x22, [x23, #888]
	ldr x21, [x23, #904]
	movz x19, #1, lsl #0
	cbz x21, 24f
25:
	add x12, x23, #1104
	add x13, x23, #1200
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	ldp x9, x10, [x12, #64]
	stp x9, x10, [x13, #64]
	ldp x9, x10, [x12, #80]
	stp x9, x10, [x13, #80]
	rev w9, w19
	str w9, [x23, #1384]
	add x0, x23, #1200
	add x1, x20, #64
	add x2, x23, #1384
	movz x3, #4, lsl #0
	add x4, x23, #0
	ldr x16, [sp, #1616]
	blr x16
	add x0, x23, #1200
	add x1, x23, #1008
	add x2, x20, #68
	add x3, x23, #1296
	add x4, x23, #0
	ldr x16, [sp, #1640]
	blr x16
	add x12, x23, #1296
	add x13, x23, #1324
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldr x9, [x12, #16]
	str x9, [x13, #16]
	ldr w9, [x12, #24]
	str w9, [x13, #24]
	add x0, x23, #912
	add x1, x23, #1296
	ldr x2, [x23, #896]
	add x3, x23, #1324
	add x4, x23, #0
	bl {vg_pbkdf2_hmac_sha224_iterate_core}
	movz x11, #28, lsl #0
	sub x9, x21, #28
	lsr x9, x9, #63
	cbz x9, 26f
	add x11, x21, #0
26:
	movz x24, #0, lsl #0
27:
	add x12, x23, x24
	ldrb w9, [x12, #1324]
	add x13, x22, x24
	strb w9, [x13, #0]
	add x24, x24, #1
	sub x11, x11, #1
	cbnz x11, 27b
	add x22, x22, x24
	add x19, x19, #1
	sub x21, x21, x24
	cbnz x21, 25b
24:
	ldr x19, [x23, #832]
	ldr x20, [x23, #840]
	ldr x21, [x23, #848]
	ldr x22, [x23, #856]
	ldr x24, [x23, #864]
	ldr x30, [x23, #872]
	ldr x23, [x23, #880]
	add sp, sp, #1600
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
