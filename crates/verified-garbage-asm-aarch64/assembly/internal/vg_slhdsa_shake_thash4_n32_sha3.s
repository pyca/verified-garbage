// The functions of `src/internal/vg_slhdsa_shake_thash4_n32_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x4, #936]
	str x20, [x4, #944]
	str x21, [x4, #952]
	str x22, [x4, #960]
	str x23, [x4, #968]
	str x24, [x4, #976]
	str x25, [x4, #984]
	str x26, [x4, #992]
	str x27, [x4, #1000]
	add x19, x4, #0
	add x20, x0, #0
	add x21, x20, x1
	add x22, x21, x1
	add x23, x22, x1
	movz x24, #0, lsl #0
	add x25, x2, #0
	add x26, x19, #0
	movz x27, #17, lsl #0
	movi v16.2d, #0
	stp q16, q16, [x19, #0]
	stp q16, q16, [x19, #32]
	stp q16, q16, [x19, #64]
	stp q16, q16, [x19, #96]
	stp q16, q16, [x19, #128]
	stp q16, q16, [x19, #160]
	stp q16, q16, [x19, #192]
	stp q16, q16, [x19, #224]
	stp q16, q16, [x19, #256]
	stp q16, q16, [x19, #288]
	stp q16, q16, [x19, #320]
	stp q16, q16, [x19, #352]
	stp q16, q16, [x19, #384]
	stp q16, q16, [x19, #416]
	stp q16, q16, [x19, #448]
	stp q16, q16, [x19, #480]
	stp q16, q16, [x19, #512]
	stp q16, q16, [x19, #544]
	stp q16, q16, [x19, #576]
	stp q16, q16, [x19, #608]
	stp q16, q16, [x19, #640]
	stp q16, q16, [x19, #672]
	stp q16, q16, [x19, #704]
	stp q16, q16, [x19, #736]
	stp q16, q16, [x19, #768]
20:
	sub x13, x26, x19
	lsr x13, x13, #1
	add x13, x19, x13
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
	ldr x11, [x13, #400]
	ldr x12, [x13, #600]
	eor x11, x11, x9
	eor x12, x12, x10
	str x11, [x13, #400]
	str x12, [x13, #600]
	add x24, x24, #8
	add x26, x26, #16
	sub x25, x25, #8
	sub x27, x27, #1
	cbz x27, 21f
	b 22f
21:
	add x2, x19, #800
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #400
	movz x3, #0, lsl #0
	bl {vg_keccak_f1600_x2half_x1_sha3}
	ldr x30, [x19, #928]
	add x2, x19, #800
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #600
	movz x3, #1, lsl #0
	bl {vg_keccak_f1600_x2half_x1_sha3}
	ldr x30, [x19, #928]
	add x26, x19, #0
	movz x27, #17, lsl #0
22:
	cbnz x25, 20b
	sub x13, x26, x19
	lsr x13, x13, #1
	add x13, x19, x13
	movz x10, #31, lsl #0
	ldr x9, [x26, #0]
	eor x9, x9, x10
	str x9, [x26, #0]
	ldr x9, [x26, #8]
	eor x9, x9, x10
	str x9, [x26, #8]
	ldr x9, [x13, #400]
	eor x9, x9, x10
	str x9, [x13, #400]
	ldr x9, [x13, #600]
	eor x9, x9, x10
	str x9, [x13, #600]
	movz x10, #32768, lsl #48
	ldr x9, [x19, #256]
	eor x9, x9, x10
	str x9, [x19, #256]
	ldr x9, [x19, #264]
	eor x9, x9, x10
	str x9, [x19, #264]
	ldr x9, [x19, #528]
	eor x9, x9, x10
	str x9, [x19, #528]
	ldr x9, [x19, #728]
	eor x9, x9, x10
	str x9, [x19, #728]
	add x2, x19, #800
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #400
	movz x3, #0, lsl #0
	bl {vg_keccak_f1600_x2half_x1_sha3}
	ldr x30, [x19, #928]
	add x2, x19, #800
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x19, #600
	movz x3, #1, lsl #0
	bl {vg_keccak_f1600_x2half_x1_sha3}
	ldr x30, [x19, #928]
	ldp x9, x10, [x19, #0]
	str x9, [x20, #64]
	str x10, [x21, #64]
	ldp x9, x10, [x19, #16]
	str x9, [x20, #72]
	str x10, [x21, #72]
	ldp x9, x10, [x19, #32]
	str x9, [x20, #80]
	str x10, [x21, #80]
	ldp x9, x10, [x19, #48]
	str x9, [x20, #88]
	str x10, [x21, #88]
	ldr x9, [x19, #400]
	ldr x10, [x19, #600]
	str x9, [x22, #64]
	str x10, [x23, #64]
	ldr x9, [x19, #408]
	ldr x10, [x19, #608]
	str x9, [x22, #72]
	str x10, [x23, #72]
	ldr x9, [x19, #416]
	ldr x10, [x19, #616]
	str x9, [x22, #80]
	str x10, [x23, #80]
	ldr x9, [x19, #424]
	ldr x10, [x19, #624]
	str x9, [x22, #88]
	str x10, [x23, #88]
	ldr x20, [x19, #944]
	ldr x21, [x19, #952]
	ldr x22, [x19, #960]
	ldr x23, [x19, #968]
	ldr x24, [x19, #976]
	ldr x25, [x19, #984]
	ldr x26, [x19, #992]
	ldr x27, [x19, #1000]
	ldr x19, [x19, #936]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
