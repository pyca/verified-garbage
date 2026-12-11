// The functions of `src/internal/vg_p521_sqr58_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_sqr58_add:
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
