// The functions of `src/internal/vg_p521_dbl58_neon_tail.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_dbl58_neon_tail:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
	bl {vg_p521_sqr58_add}
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	bl {vg_p521_mul58_add}
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
