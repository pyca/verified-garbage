// The functions of `src/internal/vg_p384_joint_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_joint_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v31.2d, x30
	ldr x1, [x0, #576]
	cbnz x1, 20f
	add x26, x0, #480
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #0
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #528
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #48
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	movz x1, #1, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #96
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #1, lsl #0
	str x1, [x0, #576]
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x5, x0, #192
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	add x5, x0, #240
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x5, x0, #144
	add x26, x0, #192
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x5, x0, #192
	add x26, x0, #144
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_mul_wide}
	add x5, x0, #144
	add x26, x0, #144
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	b 21f
20:
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #480
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #192
	bl {vg_p384_plain_mul}
	add x5, x0, #144
	add x26, x0, #144
	add x27, x0, #0
	bl {vg_p384_plain_sub}
	add x5, x0, #192
	add x26, x0, #192
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #240
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #240
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #0
	bl {vg_p384_plain_half}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #288
	bl {vg_p384_plain_sqr_add}
	add x5, x0, #0
	add x26, x0, #0
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x5, x0, #240
	add x26, x0, #0
	add x27, x0, #288
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #336
	add x27, x0, #48
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_mul_add}
	add x5, x0, #288
	add x26, x0, #240
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul_wide}
	ldr x1, [x0, #584]
	movz x2, #1, lsl #0
	eor x1, x1, x2
	str x1, [x0, #584]
	add x26, x0, #96
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movz x1, #0, lsl #0
	orr x1, x1, x17
	orr x1, x1, x22
	orr x1, x1, x23
	orr x1, x1, x11
	orr x1, x1, x12
	orr x1, x1, x13
	cbnz x1, 22f
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #240
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movz x1, #0, lsl #0
	orr x1, x1, x17
	orr x1, x1, x22
	orr x1, x1, x23
	orr x1, x1, x11
	orr x1, x1, x12
	orr x1, x1, x13
	cbnz x1, 23f
	add x26, x0, #480
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #0
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #528
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #48
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	movz x1, #1, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #96
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #1, lsl #0
	str x1, [x0, #576]
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x5, x0, #192
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	add x5, x0, #240
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x5, x0, #144
	add x26, x0, #192
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x5, x0, #192
	add x26, x0, #144
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_mul_wide}
	add x5, x0, #144
	add x26, x0, #144
	add x27, x0, #144
	bl {vg_p384_plain_sub}
	bl {vg_p384_plain_double}
	b 24f
23:
	movz x1, #0, lsl #0
	str x1, [x0, #576]
24:
22:
21:
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
