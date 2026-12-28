// The functions of `src/internal/vg_p521_tfwd58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_tfwd58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v24.d[0], x30
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #2520
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #2592
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	bl {vg_p521_dbl58}
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #576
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
	add x27, x0, #792
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	umov x16, v26.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
20:
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #728]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #736]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #744]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #752]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #760]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #768]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #776]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #784]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl {vg_p521_sqr58_add}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58}
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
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
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #792
	bl {vg_p521_mul58_add}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	umov x16, v30.d[0]
	umov x17, v26.d[0]
	sub x16, x17, x16
	movz x17, #144, lsl #0
	mul x16, x16, x17
	add x17, x0, #2520
	add x17, x17, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	sub x17, x17, x0
	sub x17, x17, #2520
	lsr x17, x17, #1
	add x17, x17, x0
	add x17, x17, #1368
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x30, v24.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
