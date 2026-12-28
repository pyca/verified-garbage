// The functions of `src/internal/vg_p384_plain_double.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_plain_double:
	mov v22.d[1], x19
	movz x7, #0, lsl #0
	ldp x1, x2, [x0, #48]
	ldp x3, x4, [x0, #64]
	mul x5, x1, x3
	umulh x6, x1, x2
	mul x8, x1, x4
	umulh x9, x1, x3
	ldp x10, x11, [x0, #80]
	mul x12, x1, x10
	umulh x13, x1, x4
	adds x5, x5, x6
	mul x6, x1, x11
	umulh x14, x1, x10
	adcs x8, x8, x9
	umulh x9, x1, x11
	adcs x12, x12, x13
	mul x13, x2, x3
	adcs x6, x6, x14
	mul x14, x2, x4
	adc x9, x9, x7
	mul x15, x2, x10
	adds x8, x8, x13
	mul x13, x2, x11
	adcs x12, x12, x14
	adcs x6, x6, x15
	umulh x14, x2, x3
	adcs x9, x9, x13
	umulh x13, x2, x4
	adc x15, x7, x7
	umulh x16, x2, x10
	adds x12, x12, x14
	umulh x14, x2, x11
	adcs x6, x6, x13
	mul x13, x3, x4
	adcs x9, x9, x16
	mul x16, x3, x10
	adc x14, x15, x14
	mul x15, x3, x11
	adds x6, x6, x13
	adcs x9, x9, x16
	umulh x13, x3, x4
	adcs x14, x14, x15
	umulh x15, x3, x10
	adc x16, x7, x7
	umulh x17, x3, x11
	adds x9, x9, x13
	mul x13, x4, x10
	adcs x14, x14, x15
	mul x15, x4, x11
	adc x16, x16, x17
	adds x13, x14, x13
	umulh x14, x4, x10
	adcs x15, x16, x15
	umulh x16, x4, x11
	adc x17, x7, x7
	mul x19, x10, x11
	adds x14, x15, x14
	mul x15, x1, x2
	umulh x20, x10, x11
	adc x16, x17, x16
	lsl x17, x15, #1
	umulh x21, x1, x1
	adds x16, x16, x19
	extr x15, x5, x15, #63
	mul x19, x2, x2
	adc x20, x20, x7
	extr x5, x8, x5, #63
	umulh x22, x2, x2
	adds x17, x17, x21
	extr x8, x12, x8, #63
	mul x21, x3, x3
	adcs x15, x15, x19
	extr x12, x6, x12, #63
	umulh x19, x3, x3
	adcs x5, x5, x22
	extr x6, x9, x6, #63
	mul x22, x4, x4
	adcs x8, x8, x21
	extr x9, x13, x9, #63
	umulh x21, x4, x4
	adcs x12, x12, x19
	extr x13, x14, x13, #63
	mul x19, x10, x10
	adcs x6, x6, x22
	extr x14, x16, x14, #63
	umulh x22, x10, x10
	adcs x9, x9, x21
	extr x16, x20, x16, #63
	mul x21, x11, x11
	adcs x13, x13, x19
	lsr x19, x20, #63
	umulh x20, x11, x11
	adcs x14, x14, x22
	ldp x22, x23, [x0, #144]
	mul x24, x22, x2
	umulh x25, x22, x1
	adcs x16, x16, x21
	mul x21, x22, x3
	umulh x26, x22, x2
	adc x19, x19, x20
	mul x20, x22, x4
	umulh x27, x22, x3
	adds x24, x24, x25
	mul x25, x22, x10
	str x15, [x0, #192]
	umulh x15, x22, x4
	adcs x21, x21, x26
	mul x26, x22, x11
	str x17, [x0, #200]
	umulh x17, x22, x10
	adcs x20, x20, x27
	umulh x27, x22, x11
	adcs x15, x25, x15
	adcs x17, x26, x17
	adc x25, x27, x7
	adds x5, x5, x14
	adcs x8, x8, x16
	adcs x12, x12, x19
	adcs x6, x6, x16
	mul x26, x23, x1
	adcs x9, x9, x19
	mul x27, x23, x2
	adc x22, x7, x7
	str x13, [x0, #208]
	mul x13, x23, x3
	adds x24, x24, x26
	mul x26, x23, x4
	adcs x21, x21, x27
	mul x27, x23, x10
	adcs x13, x20, x13
	mul x20, x23, x11
	adcs x15, x15, x26
	adcs x17, x17, x27
	lsl x26, x14, #32
	adcs x20, x25, x20
	extr x25, x16, x14, #32
	adc x27, x7, x7
	extr x16, x19, x16, #32
	subs x5, x5, x26
	extr x19, x7, x19, #32
	sbcs x26, x26, x25
	sbcs x25, x25, x16
	str x24, [x0, #216]
	umulh x24, x23, x1
	sbcs x16, x16, x19
	str x5, [x0, #224]
	umulh x5, x23, x2
	sbc x19, x19, x7
	str x22, [x0, #232]
	umulh x22, x23, x3
	adds x21, x21, x24
	umulh x24, x23, x4
	adcs x5, x13, x5
	umulh x13, x23, x10
	adcs x15, x15, x22
	umulh x22, x23, x11
	adcs x17, x17, x24
	ldp x23, x24, [x0, #160]
	mul x24, x23, x1
	adcs x13, x20, x13
	mul x20, x23, x2
	adc x22, x27, x22
	mul x27, x23, x3
	adds x21, x21, x24
	mul x24, x23, x4
	adcs x5, x5, x20
	mul x20, x23, x10
	adcs x15, x15, x27
	mul x27, x23, x11
	adcs x17, x17, x24
	adcs x13, x13, x20
	adcs x20, x22, x27
	movz x22, #1, lsl #0
	adc x24, x7, x7
	adds x14, x25, x14
	umulh x25, x23, x1
	adcs x16, x16, x22
	umulh x27, x23, x2
	adc x19, x19, x7
	str x22, [x0, #240]
	umulh x22, x23, x3
	adds x5, x5, x25
	umulh x25, x23, x4
	adcs x15, x15, x27
	umulh x27, x23, x10
	adcs x17, x17, x22
	umulh x22, x23, x11
	adcs x13, x13, x25
	adcs x20, x20, x27
	adc x22, x24, x22
	adds x8, x8, x26
	adcs x12, x12, x14
	adcs x6, x6, x16
	adcs x9, x9, x19
	ldp x14, x16, [x0, #168]
	mul x19, x14, x1
	ldp x24, x23, [x0, #200]
	ldp x26, x25, [x0, #224]
	adcs x23, x23, x25
	mul x25, x14, x2
	adc x27, x7, x7
	str x21, [x0, #232]
	mul x21, x14, x3
	adds x5, x5, x19
	mul x19, x14, x4
	adcs x15, x15, x25
	mul x25, x14, x10
	adcs x17, x17, x21
	mul x21, x14, x11
	adcs x13, x13, x19
	adcs x19, x20, x25
	mul x20, x1, x1
	adcs x21, x22, x21
	adc x22, x7, x7
	adds x20, x20, x6
	adcs x24, x24, x9
	ldr x25, [x0, #192]
	adcs x25, x25, x23
	adcs x26, x26, x9
	str x5, [x0, #224]
	umulh x5, x14, x1
	adcs x8, x8, x23
	str x12, [x0, #192]
	umulh x12, x14, x2
	str x8, [x0, #200]
	adc x8, x27, x7
	str x8, [x0, #208]
	umulh x8, x14, x3
	adds x5, x15, x5
	umulh x15, x14, x4
	adcs x12, x17, x12
	umulh x17, x14, x10
	adcs x8, x13, x8
	umulh x13, x14, x11
	adcs x14, x19, x15
	mul x15, x16, x1
	adcs x17, x21, x17
	mul x19, x16, x2
	adc x13, x22, x13
	mul x21, x16, x3
	adds x5, x5, x15
	mul x15, x16, x4
	adcs x12, x12, x19
	mul x19, x16, x10
	adcs x8, x8, x21
	mul x21, x16, x11
	adcs x14, x14, x15
	adcs x15, x17, x19
	lsl x17, x6, #32
	adcs x13, x13, x21
	extr x19, x9, x6, #32
	adc x21, x7, x7
	extr x9, x23, x9, #32
	subs x20, x20, x17
	extr x22, x27, x23, #32
	sbcs x17, x17, x19
	sbcs x19, x19, x9
	umulh x23, x16, x1
	sbcs x9, x9, x22
	str x20, [x0, #248]
	umulh x20, x16, x2
	sbc x22, x22, x7
	str x5, [x0, #256]
	umulh x5, x16, x3
	adds x12, x12, x23
	umulh x23, x16, x4
	adcs x8, x8, x20
	umulh x20, x16, x10
	adcs x5, x14, x5
	umulh x14, x16, x11
	adcs x15, x15, x23
	adcs x13, x13, x20
	adc x14, x21, x14
	adds x6, x19, x6
	ldp x16, x19, [x0, #184]
	mul x20, x16, x1
	adcs x9, x9, x27
	mul x21, x16, x2
	adc x22, x22, x7
	mul x23, x16, x3
	adds x12, x12, x20
	mul x20, x16, x4
	adcs x8, x8, x21
	mul x21, x16, x10
	adcs x5, x5, x23
	mul x23, x16, x11
	adcs x15, x15, x20
	adcs x13, x13, x21
	adcs x14, x14, x23
	adc x20, x7, x7
	adds x17, x24, x17
	adcs x6, x25, x6
	adcs x9, x26, x9
	ldp x21, x23, [x0, #200]
	adcs x21, x21, x22
	umulh x22, x16, x1
	adcs x19, x19, x23
	umulh x23, x16, x2
	sbc x24, x7, x7
	umulh x25, x16, x3
	adds x8, x8, x22
	umulh x22, x16, x4
	adcs x5, x5, x23
	umulh x23, x16, x10
	adcs x15, x15, x25
	umulh x16, x16, x11
	adcs x13, x13, x22
	ldr x22, [x0, #144]
	mul x22, x22, x1
	adcs x14, x14, x23
	adc x16, x20, x16
	ldp x20, x23, [x0, #384]
	adds x20, x22, x20
	ldp x22, x25, [x0, #216]
	adcs x22, x22, x23
	ldr x23, [x0, #232]
	ldp x26, x27, [x0, #400]
	adcs x23, x23, x26
	adcs x25, x25, x27
	ldp x27, x26, [x0, #248]
	ldp x11, x10, [x0, #416]
	adcs x11, x26, x11
	adcs x10, x12, x10
	ldp x12, x26, [x0, #432]
	adcs x8, x8, x12
	adcs x5, x5, x26
	ldp x12, x26, [x0, #448]
	adcs x12, x15, x12
	adcs x13, x13, x26
	lsr x15, x24, #32
	ldp x26, x4, [x0, #464]
	adcs x14, x14, x26
	sub x26, x7, x15
	adcs x4, x16, x4
	adc x16, x7, x7
	lsr x24, x24, #63
	subs x26, x27, x26
	sbcs x15, x17, x15
	sbcs x6, x6, x24
	sbcs x9, x9, x7
	ldp x17, x24, [x0, #0]
	mul x27, x17, x15
	umulh x3, x17, x26
	sbcs x21, x21, x7
	mul x1, x17, x6
	umulh x2, x17, x15
	sbcs x19, x19, x7
	str x23, [x0, #248]
	mul x23, x17, x9
	str x22, [x0, #256]
	umulh x22, x17, x6
	adds x3, x27, x3
	mul x27, x17, x21
	str x20, [x0, #224]
	umulh x20, x17, x9
	adcs x1, x1, x2
	mul x2, x17, x19
	str x12, [x0, #232]
	umulh x12, x17, x21
	adcs x22, x23, x22
	umulh x23, x17, x19
	adcs x20, x27, x20
	adcs x2, x2, x12
	adc x12, x23, x7
	adds x23, x25, x13
	adcs x11, x11, x14
	adcs x10, x10, x4
	adcs x8, x8, x14
	mul x25, x24, x26
	adcs x5, x5, x4
	mul x27, x24, x15
	adc x17, x16, x7
	str x17, [x0, #216]
	mul x17, x24, x6
	adds x3, x3, x25
	mul x25, x24, x9
	adcs x1, x1, x27
	mul x27, x24, x21
	adcs x17, x22, x17
	mul x22, x24, x19
	adcs x20, x20, x25
	adcs x2, x2, x27
	lsl x25, x13, #32
	adcs x12, x12, x22
	extr x22, x14, x13, #32
	adc x27, x7, x7
	extr x14, x4, x14, #32
	subs x23, x23, x25
	extr x4, x16, x4, #32
	sbcs x25, x25, x22
	sbcs x22, x22, x14
	str x3, [x0, #208]
	umulh x3, x24, x26
	sbcs x14, x14, x4
	str x23, [x0, #192]
	umulh x23, x24, x15
	sbc x4, x4, x7
	str x5, [x0, #200]
	umulh x5, x24, x6
	adds x1, x1, x3
	umulh x3, x24, x9
	adcs x17, x17, x23
	umulh x23, x24, x21
	adcs x5, x20, x5
	umulh x20, x24, x19
	adcs x2, x2, x3
	adcs x3, x12, x23
	ldp x12, x23, [x0, #240]
	add x16, x12, x16
	adc x20, x27, x20
	adds x13, x22, x13
	ldp x22, x24, [x0, #16]
	mul x27, x22, x26
	adcs x14, x14, x16
	mul x16, x22, x15
	adc x4, x4, x7
	mul x12, x22, x6
	adds x1, x1, x27
	mul x27, x22, x9
	adcs x16, x17, x16
	mul x17, x22, x21
	adcs x5, x5, x12
	mul x12, x22, x19
	adcs x2, x2, x27
	adcs x3, x3, x17
	adcs x12, x20, x12
	adc x17, x7, x7
	adds x11, x11, x25
	adcs x10, x10, x13
	adcs x8, x8, x14
	ldp x14, x13, [x0, #192]
	adcs x4, x13, x4
	umulh x13, x22, x26
	ldp x25, x20, [x0, #224]
	ldr x27, [x0, #216]
	adcs x20, x20, x27
	umulh x27, x22, x15
	str x1, [x0, #216]
	adc x1, x7, x7
	str x10, [x0, #232]
	umulh x10, x22, x6
	adds x13, x16, x13
	umulh x16, x22, x9
	adcs x5, x5, x27
	umulh x27, x22, x21
	adcs x2, x2, x10
	umulh x10, x22, x19
	adcs x3, x3, x16
	adcs x12, x12, x27
	adc x10, x17, x10
	adds x16, x25, x8
	ldr x17, [x0, #256]
	adcs x17, x17, x4
	adcs x22, x23, x20
	adcs x14, x14, x4
	mul x23, x24, x26
	adcs x11, x11, x20
	mul x25, x24, x15
	adc x27, x1, x7
	str x27, [x0, #192]
	mul x27, x24, x6
	adds x13, x13, x23
	mul x23, x24, x9
	adcs x5, x5, x25
	mul x25, x24, x21
	adcs x2, x2, x27
	mul x27, x24, x19
	adcs x3, x3, x23
	adcs x12, x12, x25
	umulh x23, x24, x26
	adcs x10, x10, x27
	umulh x25, x24, x15
	adc x27, x7, x7
	str x13, [x0, #248]
	umulh x13, x24, x6
	adds x5, x5, x23
	umulh x23, x24, x9
	adcs x2, x2, x25
	umulh x25, x24, x21
	adcs x3, x3, x13
	umulh x13, x24, x19
	adcs x12, x12, x23
	lsl x23, x8, #32
	adcs x10, x10, x25
	extr x24, x4, x8, #32
	adc x13, x27, x13
	extr x4, x20, x4, #32
	subs x16, x16, x23
	extr x20, x1, x20, #32
	sbcs x23, x23, x24
	sbcs x24, x24, x4
	ldp x25, x27, [x0, #32]
	mul x27, x25, x26
	sbcs x4, x4, x20
	str x16, [x0, #256]
	mul x16, x25, x15
	sbc x20, x20, x7
	str x11, [x0, #224]
	mul x11, x25, x6
	adds x5, x5, x27
	mul x27, x25, x9
	adcs x2, x2, x16
	mul x16, x25, x21
	adcs x3, x3, x11
	mul x11, x25, x19
	adcs x12, x12, x27
	adcs x10, x10, x16
	adcs x11, x13, x11
	adc x13, x7, x7
	adds x8, x24, x8
	umulh x16, x25, x26
	adcs x1, x4, x1
	umulh x4, x25, x15
	adc x20, x20, x7
	umulh x24, x25, x6
	adds x2, x2, x16
	umulh x16, x25, x9
	adcs x3, x3, x4
	umulh x4, x25, x21
	adcs x12, x12, x24
	umulh x24, x25, x19
	adcs x10, x10, x16
	adcs x4, x11, x4
	adc x11, x13, x24
	adds x13, x17, x23
	adcs x8, x22, x8
	adcs x1, x14, x1
	ldp x14, x16, [x0, #224]
	adcs x14, x14, x20
	ldr x17, [x0, #40]
	mul x20, x17, x26
	ldr x22, [x0, #192]
	adcs x16, x16, x22
	mul x22, x17, x15
	sbc x23, x7, x7
	mul x24, x17, x6
	adds x2, x2, x20
	mul x20, x17, x9
	adcs x3, x3, x22
	mul x22, x17, x21
	adcs x12, x12, x24
	mul x24, x17, x19
	adcs x10, x10, x20
	lsr x20, x23, #32
	adcs x4, x4, x22
	sub x22, x7, x20
	adcs x11, x11, x24
	adc x24, x7, x7
	lsr x23, x23, #63
	ldp x27, x25, [x0, #248]
	subs x22, x25, x22
	sbcs x13, x13, x20
	stp x22, x13, [x0, #144]
	sbcs x8, x8, x23
	sbcs x1, x1, x7
	umulh x20, x17, x26
	stp x8, x1, [x0, #160]
	sbcs x14, x14, x7
	umulh x23, x17, x15
	sbcs x16, x16, x7
	umulh x25, x17, x6
	stp x14, x16, [x0, #176]
	adds x3, x3, x20
	umulh x20, x17, x9
	adcs x12, x12, x23
	umulh x23, x17, x21
	adcs x10, x10, x25
	umulh x17, x17, x19
	adcs x4, x4, x20
	mul x20, x22, x8
	umulh x25, x22, x13
	adcs x11, x11, x23
	mul x23, x22, x1
	str x19, [x0, #256]
	umulh x19, x22, x8
	adc x17, x24, x17
	mul x24, x22, x14
	str x21, [x0, #192]
	umulh x21, x22, x1
	adds x20, x20, x25
	mul x25, x22, x16
	str x9, [x0, #232]
	umulh x9, x22, x14
	adcs x19, x23, x19
	umulh x23, x22, x16
	adcs x21, x24, x21
	adcs x9, x25, x9
	adc x23, x23, x7
	adds x24, x27, x4
	adcs x5, x5, x11
	adcs x2, x2, x17
	adcs x3, x3, x11
	lsl x25, x4, #32
	adcs x12, x12, x17
	extr x27, x11, x4, #32
	adc x22, x7, x7
	extr x11, x17, x11, #32
	subs x24, x24, x25
	extr x17, x7, x17, #32
	sbcs x25, x25, x27
	sbcs x27, x27, x11
	str x15, [x0, #248]
	mul x15, x13, x8
	sbcs x11, x11, x17
	str x6, [x0, #224]
	mul x6, x13, x1
	sbc x17, x17, x7
	str x20, [x0, #200]
	mul x20, x13, x14
	adds x15, x19, x15
	mul x19, x13, x16
	adcs x6, x21, x6
	adcs x9, x9, x20
	adcs x19, x23, x19
	adc x20, x7, x7
	adds x4, x27, x4
	umulh x21, x13, x8
	ldr x23, [x0, #240]
	adcs x11, x11, x23
	umulh x27, x13, x1
	adc x17, x17, x7
	umulh x23, x13, x14
	adds x6, x6, x21
	umulh x21, x13, x16
	adcs x9, x9, x27
	adcs x19, x19, x23
	adc x20, x20, x21
	adds x5, x5, x25
	adcs x2, x2, x4
	adcs x3, x3, x11
	adcs x4, x12, x17
	mul x11, x8, x1
	adcs x10, x10, x22
	mul x12, x8, x14
	adc x17, x7, x7
	mul x21, x8, x16
	adds x9, x9, x11
	adcs x11, x19, x12
	ldr x12, [x0, #0]
	mul x12, x12, x26
	adcs x19, x20, x21
	adc x20, x7, x7
	adds x12, x12, x3
	ldp x21, x22, [x0, #208]
	adcs x21, x21, x4
	adcs x22, x22, x10
	adcs x23, x24, x4
	umulh x24, x8, x1
	adcs x5, x5, x10
	umulh x25, x8, x14
	adc x27, x17, x7
	str x26, [x0, #216]
	umulh x26, x8, x16
	adds x11, x11, x24
	mul x24, x1, x14
	adcs x19, x19, x25
	mul x25, x1, x16
	adc x20, x20, x26
	adds x19, x19, x24
	lsl x24, x3, #32
	adcs x20, x20, x25
	extr x25, x4, x3, #32
	adc x26, x7, x7
	extr x4, x10, x4, #32
	subs x12, x12, x24
	extr x10, x17, x10, #32
	sbcs x24, x24, x25
	sbcs x25, x25, x4
	str x12, [x0, #208]
	umulh x12, x1, x14
	sbcs x4, x4, x10
	umulh x8, x1, x16
	sbc x10, x10, x7
	mul x1, x14, x16
	adds x12, x20, x12
	umulh x20, x14, x16
	adc x8, x26, x8
	adds x1, x8, x1
	adc x8, x20, x7
	adds x3, x25, x3
	adcs x4, x4, x17
	adc x10, x10, x7
	adds x17, x21, x24
	adcs x3, x22, x3
	adcs x4, x23, x4
	ldr x20, [x0, #144]
	mul x21, x20, x13
	adcs x5, x5, x10
	lsl x10, x21, #1
	umulh x22, x20, x20
	adcs x2, x2, x27
	ldp x23, x24, [x0, #200]
	extr x21, x23, x21, #63
	mul x25, x13, x13
	adc x26, x7, x7
	extr x23, x15, x23, #63
	umulh x27, x13, x13
	adds x10, x10, x22
	extr x15, x6, x15, #63
	ldp x22, x13, [x0, #160]
	mul x20, x22, x22
	adcs x21, x21, x25
	extr x6, x9, x6, #63
	umulh x25, x22, x22
	adcs x23, x23, x27
	extr x9, x11, x9, #63
	mul x27, x13, x13
	adcs x15, x15, x20
	extr x11, x19, x11, #63
	umulh x20, x13, x13
	adcs x6, x6, x25
	extr x19, x12, x19, #63
	mul x25, x14, x14
	adcs x9, x9, x27
	extr x12, x1, x12, #63
	umulh x27, x14, x14
	adcs x11, x11, x20
	extr x1, x8, x1, #63
	mul x20, x16, x16
	adcs x19, x19, x25
	sub x25, x7, x26
	lsr x8, x8, #63
	umulh x26, x16, x16
	adcs x12, x12, x27
	lsr x27, x25, #32
	adcs x1, x1, x20
	lsl x20, x25, #32
	adc x8, x8, x26
	add x26, x25, x25
	subs x24, x27, x24
	sbcs x17, x20, x17
	sbcs x3, x26, x3
	sbcs x4, x25, x4
	ldp x26, x20, [x0, #88]
	ldp x16, x27, [x0, #48]
	mul x14, x20, x27
	umulh x13, x20, x16
	sbcs x5, x25, x5
	str x19, [x0, #208]
	ldp x22, x19, [x0, #64]
	str x11, [x0, #200]
	mul x11, x20, x22
	str x9, [x0, #264]
	umulh x9, x20, x27
	sbcs x2, x25, x2
	mul x25, x20, x19
	str x8, [x0, #272]
	umulh x8, x20, x22
	adds x13, x14, x13
	ldr x14, [x0, #80]
	str x1, [x0, #280]
	mul x1, x20, x14
	str x12, [x0, #288]
	umulh x12, x20, x19
	adcs x9, x11, x9
	mul x11, x20, x26
	umulh x19, x20, x14
	adcs x8, x25, x8
	umulh x25, x20, x26
	adcs x1, x1, x12
	adcs x11, x11, x19
	adc x12, x25, x7
	adds x19, x24, x24
	adcs x25, x17, x17
	adcs x20, x3, x3
	str x3, [x0, #296]
	adcs x3, x4, x4
	str x4, [x0, #304]
	adcs x4, x5, x5
	str x5, [x0, #312]
	str x17, [x0, #320]
	ldp x5, x17, [x0, #216]
	str x24, [x0, #328]
	mul x24, x5, x17
	ldp x26, x14, [x0, #248]
	str x6, [x0, #336]
	umulh x6, x5, x26
	adcs x26, x2, x2
	str x2, [x0, #344]
	ldr x2, [x0, #232]
	str x26, [x0, #352]
	mul x26, x5, x2
	str x15, [x0, #360]
	umulh x15, x5, x17
	adc x17, x7, x7
	str x17, [x0, #368]
	ldr x17, [x0, #192]
	str x4, [x0, #376]
	mul x4, x5, x17
	str x23, [x0, #480]
	umulh x23, x5, x2
	adds x6, x24, x6
	mul x24, x5, x14
	str x6, [x0, #488]
	umulh x6, x5, x17
	adcs x15, x26, x15
	umulh x26, x5, x14
	adcs x4, x4, x23
	ldr x23, [x0, #104]
	mul x5, x23, x16
	adcs x6, x24, x6
	mul x24, x23, x27
	adc x26, x26, x7
	mul x27, x23, x22
	adds x5, x13, x5
	str x5, [x0, #496]
	ldp x13, x5, [x0, #72]
	mul x22, x23, x13
	adcs x9, x9, x24
	mul x24, x23, x5
	adcs x8, x8, x27
	ldr x27, [x0, #88]
	mul x5, x23, x27
	adcs x1, x1, x22
	adcs x11, x11, x24
	ldr x22, [x0, #144]
	mul x24, x22, x22
	adcs x5, x12, x5
	adc x12, x7, x7
	adds x19, x24, x19
	adcs x10, x10, x25
	adcs x20, x21, x20
	ldr x21, [x0, #480]
	adcs x3, x21, x3
	ldp x24, x21, [x0, #352]
	ldp x22, x25, [x0, #368]
	adcs x21, x21, x25
	str x20, [x0, #376]
	ldp x20, x25, [x0, #240]
	str x10, [x0, #360]
	ldr x10, [x0, #224]
	str x19, [x0, #480]
	mul x19, x25, x10
	ldr x10, [x0, #336]
	adcs x10, x10, x24
	mul x24, x25, x2
	adc x22, x20, x22
	mul x20, x25, x17
	adds x15, x15, x19
	mul x19, x25, x14
	adcs x4, x4, x24
	adcs x6, x6, x20
	umulh x20, x23, x16
	adcs x19, x26, x19
	ldp x24, x26, [x0, #56]
	str x15, [x0, #368]
	umulh x15, x23, x24
	str x22, [x0, #352]
	adc x22, x7, x7
	umulh x24, x23, x26
	adds x9, x9, x20
	umulh x20, x23, x13
	adcs x8, x8, x15
	ldr x15, [x0, #80]
	umulh x13, x23, x15
	adcs x1, x1, x24
	umulh x23, x23, x27
	adcs x11, x11, x20
	adcs x5, x5, x13
	adc x12, x12, x23
	ldp x20, x13, [x0, #280]
	adds x3, x3, x13
	adcs x21, x21, x20
	ldp x24, x23, [x0, #264]
	adcs x10, x10, x23
	adcs x24, x24, x20
	str x24, [x0, #264]
	ldr x24, [x0, #224]
	str x10, [x0, #336]
	umulh x10, x25, x24
	ldr x24, [x0, #200]
	adcs x24, x24, x23
	str x24, [x0, #200]
	umulh x24, x25, x2
	adc x2, x7, x7
	str x2, [x0, #504]
	umulh x2, x25, x17
	adds x4, x4, x10
	umulh x10, x25, x14
	adcs x6, x6, x24
	ldr x24, [x0, #112]
	mul x25, x24, x16
	adcs x2, x19, x2
	ldr x19, [x0, #56]
	str x4, [x0, #512]
	mul x4, x24, x19
	adc x10, x22, x10
	mul x22, x24, x26
	adds x9, x9, x25
	ldr x25, [x0, #72]
	str x9, [x0, #520]
	mul x9, x24, x25
	adcs x4, x8, x4
	mul x8, x24, x15
	adcs x1, x1, x22
	mul x22, x24, x27
	adcs x9, x11, x9
	adcs x5, x5, x8
	lsl x8, x13, #32
	adcs x11, x12, x22
	extr x12, x20, x13, #32
	adc x22, x7, x7
	extr x20, x23, x20, #32
	subs x3, x3, x8
	extr x23, x7, x23, #32
	sbcs x8, x8, x12
	sbcs x12, x12, x20
	str x3, [x0, #272]
	umulh x3, x24, x16
	sbcs x20, x20, x23
	str x21, [x0, #280]
	umulh x21, x24, x19
	sbc x23, x23, x7
	umulh x19, x24, x26
	adds x3, x4, x3
	umulh x4, x24, x25
	adcs x1, x1, x21
	umulh x21, x24, x15
	adcs x9, x9, x19
	umulh x19, x24, x27
	adcs x4, x5, x4
	ldp x5, x24, [x0, #224]
	mul x27, x5, x24
	adcs x11, x11, x21
	mul x21, x5, x17
	adc x19, x22, x19
	mul x22, x5, x14
	adds x6, x6, x27
	adcs x2, x2, x21
	adcs x10, x10, x22
	adc x21, x7, x7
	adds x12, x12, x13
	ldr x13, [x0, #120]
	mul x22, x13, x16
	ldr x27, [x0, #352]
	adcs x20, x20, x27
	ldr x27, [x0, #56]
	str x6, [x0, #352]
	mul x6, x13, x27
	adc x23, x23, x7
	mul x27, x13, x26
	adds x3, x3, x22
	mul x22, x13, x25
	adcs x1, x1, x6
	mul x6, x13, x15
	adcs x9, x9, x27
	ldr x27, [x0, #88]
	str x3, [x0, #288]
	mul x3, x13, x27
	adcs x4, x4, x22
	adcs x6, x11, x6
	umulh x11, x5, x24
	adcs x3, x19, x3
	umulh x19, x5, x17
	adc x22, x7, x7
	umulh x27, x5, x14
	adds x2, x2, x11
	adcs x10, x10, x19
	adc x11, x21, x27
	ldp x21, x19, [x0, #272]
	adds x8, x19, x8
	ldr x19, [x0, #336]
	adcs x12, x19, x12
	ldr x19, [x0, #264]
	adcs x19, x19, x20
	ldp x20, x27, [x0, #200]
	adcs x20, x20, x23
	mul x23, x24, x17
	ldr x5, [x0, #504]
	adcs x5, x27, x5
	mul x27, x24, x14
	str x2, [x0, #504]
	adc x2, x7, x7
	adds x10, x10, x23
	umulh x23, x13, x16
	adcs x11, x11, x27
	ldr x27, [x0, #56]
	str x10, [x0, #208]
	umulh x10, x13, x27
	str x12, [x0, #200]
	adc x12, x7, x7
	umulh x27, x13, x26
	adds x1, x1, x23
	umulh x23, x13, x25
	adcs x9, x9, x10
	umulh x10, x13, x15
	adcs x4, x4, x27
	ldr x27, [x0, #88]
	umulh x13, x13, x27
	adcs x6, x6, x23
	adcs x3, x3, x10
	adc x10, x22, x13
	ldr x13, [x0, #480]
	adds x13, x13, x19
	ldr x22, [x0, #360]
	adcs x22, x22, x20
	ldr x23, [x0, #376]
	adcs x23, x23, x5
	adcs x21, x21, x20
	str x21, [x0, #272]
	umulh x21, x24, x17
	adcs x8, x8, x5
	str x8, [x0, #376]
	umulh x8, x24, x14
	adc x24, x2, x7
	str x24, [x0, #360]
	ldr x24, [x0, #128]
	str x23, [x0, #480]
	mul x23, x24, x16
	adds x11, x11, x21
	ldr x21, [x0, #56]
	str x11, [x0, #264]
	mul x11, x24, x21
	adc x8, x12, x8
	mul x12, x24, x26
	adds x1, x1, x23
	mul x23, x24, x25
	adcs x9, x9, x11
	mul x11, x24, x15
	adcs x4, x4, x12
	mul x12, x24, x27
	adcs x6, x6, x23
	adcs x3, x3, x11
	mul x11, x17, x14
	adcs x10, x10, x12
	umulh x12, x17, x14
	adc x23, x7, x7
	str x1, [x0, #336]
	lsl x1, x19, #32
	adds x8, x8, x11
	extr x11, x20, x19, #32
	adc x12, x12, x7
	extr x20, x5, x20, #32
	subs x13, x13, x1
	extr x5, x2, x5, #32
	sbcs x1, x1, x11
	sbcs x11, x11, x20
	umulh x14, x24, x16
	sbcs x20, x20, x5
	umulh x16, x24, x21
	sbc x5, x5, x7
	umulh x21, x24, x26
	adds x9, x9, x14
	umulh x14, x24, x25
	adcs x4, x4, x16
	umulh x16, x24, x15
	adcs x6, x6, x21
	umulh x21, x24, x27
	adcs x3, x3, x14
	adcs x10, x10, x16
	adc x14, x23, x21
	adds x11, x11, x19
	adcs x2, x20, x2
	adc x5, x5, x7
	adds x1, x22, x1
	ldp x16, x19, [x0, #480]
	adcs x11, x16, x11
	ldp x20, x16, [x0, #264]
	adcs x2, x16, x2
	ldp x16, x21, [x0, #216]
	ldp x22, x23, [x0, #248]
	mul x24, x16, x22
	ldp x15, x27, [x0, #368]
	adcs x5, x27, x5
	lsl x27, x24, #1
	umulh x25, x16, x16
	ldr x16, [x0, #200]
	str x5, [x0, #376]
	ldp x5, x26, [x0, #352]
	adcs x16, x16, x26
	extr x24, x19, x24, #63
	mul x26, x22, x22
	str x16, [x0, #360]
	sbc x16, x7, x7
	extr x19, x15, x19, #63
	umulh x22, x22, x22
	adds x25, x27, x25
	str x25, [x0, #248]
	ldp x25, x27, [x0, #504]
	extr x15, x27, x15, #63
	str x2, [x0, #368]
	mul x2, x21, x21
	adcs x24, x24, x26
	extr x26, x5, x27, #63
	umulh x21, x21, x21
	adcs x19, x19, x22
	extr x5, x25, x5, #63
	ldr x22, [x0, #232]
	mul x27, x22, x22
	adcs x2, x15, x2
	ldr x15, [x0, #208]
	extr x25, x15, x25, #63
	umulh x22, x22, x22
	adcs x21, x26, x21
	extr x15, x20, x15, #63
	mul x26, x17, x17
	adcs x5, x5, x27
	extr x20, x8, x20, #63
	umulh x17, x17, x17
	adcs x22, x25, x22
	extr x8, x12, x8, #63
	mul x25, x23, x23
	adcs x15, x15, x26
	lsr x12, x12, #63
	umulh x23, x23, x23
	adcs x17, x20, x17
	ldr x20, [x0, #136]
	ldp x26, x27, [x0, #48]
	str x17, [x0, #256]
	mul x17, x20, x26
	adcs x8, x8, x25
	mul x25, x20, x27
	adc x12, x12, x23
	str x12, [x0, #192]
	ldp x23, x12, [x0, #64]
	str x8, [x0, #264]
	mul x8, x20, x23
	adds x9, x9, x17
	mul x17, x20, x12
	adcs x4, x4, x25
	str x15, [x0, #208]
	ldp x25, x15, [x0, #80]
	str x22, [x0, #232]
	mul x22, x20, x25
	adcs x6, x6, x8
	mul x8, x20, x15
	adcs x3, x3, x17
	lsr x17, x16, #32
	adcs x10, x10, x22
	sub x22, x7, x17
	adcs x8, x14, x8
	adc x14, x7, x7
	lsr x16, x16, #63
	subs x13, x13, x22
	sbcs x1, x1, x17
	stp x13, x1, [x0, #0]
	sbcs x11, x11, x16
	ldp x16, x17, [x0, #368]
	sbcs x16, x16, x7
	stp x11, x16, [x0, #16]
	sbcs x17, x17, x7
	ldr x22, [x0, #360]
	sbcs x22, x22, x7
	stp x17, x22, [x0, #32]
	str x5, [x0, #360]
	str x21, [x0, #376]
	ldp x21, x5, [x0, #320]
	adds x5, x13, x5
	adcs x1, x1, x21
	ldp x13, x21, [x0, #296]
	adcs x11, x11, x13
	adcs x13, x16, x21
	movn x16, #0, lsl #0
	ldr x21, [x0, #312]
	adcs x17, x17, x21
	lsr x21, x16, #32
	str x2, [x0, #312]
	ldr x2, [x0, #344]
	adcs x2, x22, x2
	lsl x22, x16, #32
	str x19, [x0, #344]
	adc x19, x7, x7
	str x24, [x0, #304]
	add x24, x16, x16
	subs x21, x5, x21
	sbcs x22, x1, x22
	sbcs x24, x11, x24
	str x9, [x0, #296]
	sbcs x9, x13, x16
	sbcs x15, x17, x16
	sbcs x16, x2, x16
	sbcs x19, x19, x7
	csel x5, x21, x5, hs
	csel x1, x22, x1, hs
	csel x11, x24, x11, hs
	csel x9, x9, x13, hs
	umulh x13, x20, x26
	csel x15, x15, x17, hs
	umulh x17, x20, x27
	csel x2, x16, x2, hs
	umulh x16, x20, x23
	adds x4, x4, x13
	umulh x12, x20, x12
	adcs x6, x6, x17
	umulh x13, x20, x25
	adcs x3, x3, x16
	ldr x16, [x0, #88]
	umulh x16, x20, x16
	adcs x10, x10, x12
	ldp x12, x17, [x0, #144]
	mul x19, x12, x1
	umulh x20, x12, x5
	adcs x8, x8, x13
	mul x13, x12, x11
	umulh x21, x12, x1
	adc x14, x14, x16
	mul x16, x12, x9
	umulh x22, x12, x11
	adds x19, x19, x20
	mul x20, x12, x15
	umulh x23, x12, x9
	adcs x13, x13, x21
	mul x21, x12, x2
	umulh x24, x12, x15
	adcs x16, x16, x22
	umulh x22, x12, x2
	adcs x20, x20, x23
	adcs x21, x21, x24
	adc x22, x22, x7
	ldp x23, x24, [x0, #288]
	adds x23, x23, x10
	ldr x25, [x0, #336]
	adcs x25, x25, x8
	adcs x24, x24, x14
	adcs x4, x4, x8
	mul x27, x17, x5
	adcs x6, x6, x14
	mul x12, x17, x1
	adc x26, x7, x7
	str x3, [x0, #296]
	mul x3, x17, x11
	adds x19, x19, x27
	mul x27, x17, x9
	adcs x12, x13, x12
	mul x13, x17, x15
	adcs x3, x16, x3
	mul x16, x17, x2
	adcs x20, x20, x27
	adcs x13, x21, x13
	lsl x21, x10, #32
	adcs x16, x22, x16
	extr x22, x8, x10, #32
	adc x27, x7, x7
	extr x8, x14, x8, #32
	subs x23, x23, x21
	extr x14, x7, x14, #32
	sbcs x21, x21, x22
	sbcs x22, x22, x8
	str x19, [x0, #336]
	umulh x19, x17, x5
	sbcs x8, x8, x14
	str x23, [x0, #288]
	umulh x23, x17, x1
	sbc x14, x14, x7
	str x26, [x0, #320]
	umulh x26, x17, x11
	adds x12, x12, x19
	umulh x19, x17, x9
	adcs x3, x3, x23
	umulh x23, x17, x15
	adcs x20, x20, x26
	umulh x17, x17, x2
	adcs x13, x13, x19
	ldp x19, x26, [x0, #160]
	mul x26, x19, x5
	adcs x16, x16, x23
	mul x23, x19, x1
	adc x17, x27, x17
	mul x27, x19, x11
	adds x12, x12, x26
	mul x26, x19, x9
	adcs x3, x3, x23
	mul x23, x19, x15
	adcs x20, x20, x27
	mul x27, x19, x2
	adcs x13, x13, x26
	adcs x16, x16, x23
	adcs x17, x17, x27
	adc x23, x7, x7
	adds x10, x22, x10
	umulh x22, x19, x5
	ldr x26, [x0, #240]
	adcs x8, x8, x26
	umulh x27, x19, x1
	adc x14, x14, x7
	umulh x26, x19, x11
	adds x3, x3, x22
	umulh x22, x19, x9
	adcs x20, x20, x27
	umulh x27, x19, x15
	adcs x13, x13, x26
	umulh x19, x19, x2
	adcs x16, x16, x22
	adcs x17, x17, x27
	adc x19, x23, x19
	adds x21, x25, x21
	adcs x10, x24, x10
	adcs x4, x4, x8
	adcs x6, x6, x14
	ldp x8, x14, [x0, #168]
	mul x22, x8, x5
	ldp x24, x23, [x0, #288]
	ldr x25, [x0, #320]
	adcs x23, x23, x25
	mul x25, x8, x1
	adc x26, x7, x7
	mul x27, x8, x11
	adds x3, x3, x22
	mul x22, x8, x9
	adcs x20, x20, x25
	mul x25, x8, x15
	adcs x13, x13, x27
	mul x27, x8, x2
	adcs x16, x16, x22
	adcs x17, x17, x25
	ldr x22, [x0, #96]
	ldr x25, [x0, #48]
	mul x22, x22, x25
	adcs x19, x19, x27
	adc x25, x7, x7
	adds x22, x22, x4
	ldr x27, [x0, #496]
	adcs x27, x27, x6
	str x3, [x0, #496]
	ldr x3, [x0, #520]
	adcs x3, x3, x23
	adcs x24, x24, x6
	str x12, [x0, #288]
	umulh x12, x8, x5
	adcs x21, x21, x23
	str x10, [x0, #520]
	umulh x10, x8, x1
	str x21, [x0, #320]
	adc x21, x26, x7
	str x21, [x0, #296]
	umulh x21, x8, x11
	adds x12, x20, x12
	umulh x20, x8, x9
	adcs x10, x13, x10
	umulh x13, x8, x15
	adcs x16, x16, x21
	umulh x8, x8, x2
	adcs x17, x17, x20
	mul x20, x14, x5
	adcs x13, x19, x13
	mul x19, x14, x1
	adc x8, x25, x8
	mul x21, x14, x11
	adds x12, x12, x20
	mul x20, x14, x9
	adcs x10, x10, x19
	mul x19, x14, x15
	adcs x16, x16, x21
	mul x21, x14, x2
	adcs x17, x17, x20
	adcs x13, x13, x19
	lsl x19, x4, #32
	adcs x8, x8, x21
	extr x20, x6, x4, #32
	adc x21, x7, x7
	extr x6, x23, x6, #32
	subs x22, x22, x19
	extr x23, x26, x23, #32
	sbcs x19, x19, x20
	sbcs x20, x20, x6
	umulh x25, x14, x5
	sbcs x6, x6, x23
	str x22, [x0, #328]
	umulh x22, x14, x1
	sbc x23, x23, x7
	str x12, [x0, #368]
	umulh x12, x14, x11
	adds x10, x10, x25
	umulh x25, x14, x9
	adcs x16, x16, x22
	umulh x22, x14, x15
	adcs x12, x17, x12
	umulh x14, x14, x2
	adcs x13, x13, x25
	adcs x8, x8, x22
	adc x14, x21, x14
	adds x4, x20, x4
	ldr x17, [x0, #184]
	mul x20, x17, x5
	adcs x6, x6, x26
	mul x21, x17, x1
	adc x22, x23, x7
	mul x23, x17, x11
	adds x10, x10, x20
	mul x20, x17, x9
	adcs x16, x16, x21
	mul x21, x17, x15
	adcs x12, x12, x23
	mul x23, x17, x2
	adcs x13, x13, x20
	adcs x8, x8, x21
	adcs x14, x14, x23
	adc x20, x7, x7
	adds x19, x27, x19
	adcs x3, x3, x4
	adcs x4, x24, x6
	ldp x21, x6, [x0, #312]
	adcs x6, x6, x22
	umulh x22, x17, x5
	ldr x23, [x0, #520]
	ldp x24, x25, [x0, #296]
	adcs x23, x23, x24
	umulh x24, x17, x1
	sbc x26, x7, x7
	umulh x27, x17, x11
	adds x16, x16, x22
	umulh x22, x17, x9
	adcs x12, x12, x24
	umulh x24, x17, x15
	adcs x13, x13, x27
	ldr x27, [x0, #144]
	mul x27, x27, x5
	umulh x17, x17, x2
	adcs x8, x8, x22
	ldr x22, [x0, #216]
	mul x22, x22, x22
	str x2, [x0, #216]
	lsl x2, x27, #1
	adcs x14, x14, x24
	ldr x24, [x0, #336]
	extr x27, x24, x27, #63
	adc x17, x20, x17
	ldr x20, [x0, #288]
	extr x24, x20, x24, #63
	adds x2, x2, x22
	ldr x22, [x0, #496]
	extr x20, x22, x20, #63
	str x2, [x0, #288]
	ldr x2, [x0, #248]
	adcs x2, x27, x2
	ldr x27, [x0, #368]
	extr x22, x27, x22, #63
	adcs x24, x24, x25
	extr x25, x10, x27, #63
	ldr x27, [x0, #344]
	adcs x20, x20, x27
	extr x10, x16, x10, #63
	adcs x21, x22, x21
	extr x16, x12, x16, #63
	ldr x22, [x0, #376]
	adcs x22, x25, x22
	extr x12, x13, x12, #63
	ldr x25, [x0, #360]
	adcs x10, x10, x25
	extr x13, x8, x13, #63
	ldr x25, [x0, #232]
	adcs x16, x16, x25
	extr x8, x14, x8, #63
	ldp x25, x27, [x0, #208]
	adcs x12, x12, x25
	extr x14, x17, x14, #63
	str x24, [x0, #208]
	ldp x25, x24, [x0, #256]
	adcs x13, x13, x25
	lsr x25, x26, #32
	lsr x17, x17, #63
	adcs x8, x8, x24
	sub x24, x7, x25
	str x2, [x0, #264]
	ldr x2, [x0, #192]
	adcs x2, x14, x2
	adc x14, x17, x7
	lsr x17, x26, #63
	ldr x26, [x0, #328]
	subs x24, x26, x24
	sbcs x19, x19, x25
	stp x24, x19, [x0, #96]
	sbcs x3, x3, x17
	sbcs x4, x4, x7
	mul x17, x5, x11
	umulh x19, x5, x1
	stp x3, x4, [x0, #112]
	sbcs x3, x6, x7
	mul x4, x5, x9
	umulh x6, x5, x11
	sbcs x23, x23, x7
	mul x24, x5, x15
	umulh x25, x5, x9
	stp x3, x23, [x0, #128]
	adds x3, x17, x19
	mul x17, x5, x27
	umulh x19, x5, x15
	adcs x4, x4, x6
	umulh x6, x5, x27
	adcs x23, x24, x25
	adcs x17, x17, x19
	adc x6, x6, x7
	adds x19, x20, x13
	adcs x20, x21, x8
	adcs x21, x22, x2
	adcs x10, x10, x8
	lsl x22, x13, #32
	adcs x16, x16, x2
	extr x24, x8, x13, #32
	adc x25, x14, x7
	extr x8, x2, x8, #32
	subs x19, x19, x22
	extr x2, x14, x2, #32
	sbcs x22, x22, x24
	sbcs x24, x24, x8
	mul x26, x1, x11
	sbcs x8, x8, x2
	str x3, [x0, #328]
	mul x3, x1, x9
	sbc x2, x2, x7
	str x5, [x0, #192]
	mul x5, x1, x15
	adds x4, x4, x26
	mul x26, x1, x27
	adcs x3, x23, x3
	adcs x5, x17, x5
	adcs x6, x6, x26
	ldr x17, [x0, #240]
	add x14, x17, x14
	adc x17, x7, x7
	adds x13, x24, x13
	umulh x23, x1, x11
	adcs x8, x8, x14
	umulh x14, x1, x9
	adc x2, x2, x7
	umulh x24, x1, x15
	adds x3, x3, x23
	umulh x23, x1, x27
	adcs x5, x5, x14
	adcs x6, x6, x24
	adc x14, x17, x23
	adds x17, x20, x22
	adcs x13, x21, x13
	adcs x8, x10, x8
	adcs x2, x16, x2
	mul x10, x11, x9
	adcs x12, x12, x25
	mul x16, x11, x15
	adc x20, x7, x7
	mul x21, x11, x27
	adds x5, x5, x10
	adcs x6, x6, x16
	adcs x10, x14, x21
	adc x14, x7, x7
	ldr x16, [x0, #288]
	adds x16, x16, x8
	ldr x21, [x0, #264]
	adcs x21, x21, x2
	ldr x22, [x0, #208]
	adcs x22, x22, x12
	adcs x19, x19, x2
	umulh x23, x11, x9
	adcs x17, x17, x12
	umulh x24, x11, x15
	adc x25, x20, x7
	umulh x26, x11, x27
	adds x6, x6, x23
	mul x23, x9, x15
	adcs x10, x10, x24
	mul x24, x9, x27
	adc x14, x14, x26
	adds x10, x10, x23
	lsl x23, x8, #32
	adcs x14, x14, x24
	extr x24, x2, x8, #32
	adc x26, x7, x7
	extr x2, x12, x2, #32
	subs x16, x16, x23
	extr x12, x20, x12, #32
	sbcs x23, x23, x24
	sbcs x24, x24, x2
	str x16, [x0, #208]
	umulh x16, x9, x15
	sbcs x2, x2, x12
	str x10, [x0, #264]
	umulh x10, x9, x27
	sbc x12, x12, x7
	str x9, [x0, #288]
	mul x9, x15, x27
	adds x14, x14, x16
	umulh x16, x15, x27
	adc x10, x26, x10
	adds x9, x10, x9
	adc x10, x16, x7
	adds x8, x24, x8
	adcs x2, x2, x20
	adc x12, x12, x7
	adds x16, x21, x23
	adcs x8, x22, x8
	ldr x20, [x0, #192]
	mul x21, x20, x1
	adcs x2, x19, x2
	adcs x12, x17, x12
	lsl x17, x21, #1
	umulh x19, x20, x20
	adcs x13, x13, x25
	ldr x22, [x0, #328]
	extr x21, x22, x21, #63
	mul x23, x1, x1
	sbc x24, x7, x7
	extr x22, x4, x22, #63
	umulh x1, x1, x1
	adds x17, x17, x19
	extr x4, x3, x4, #63
	mul x19, x11, x11
	adcs x21, x21, x23
	extr x3, x5, x3, #63
	umulh x11, x11, x11
	adcs x1, x22, x1
	extr x5, x6, x5, #63
	ldr x22, [x0, #288]
	mul x23, x22, x22
	stp x21, x1, [x0, #400]
	adcs x1, x4, x19
	ldr x4, [x0, #264]
	extr x6, x4, x6, #63
	umulh x19, x22, x22
	adcs x3, x3, x11
	extr x4, x14, x4, #63
	mul x11, x15, x15
	stp x1, x3, [x0, #416]
	adcs x1, x5, x23
	extr x3, x9, x14, #63
	umulh x5, x15, x15
	adcs x6, x6, x19
	extr x9, x10, x9, #63
	mul x14, x27, x27
	stp x1, x6, [x0, #432]
	adcs x1, x4, x11
	lsr x4, x24, #32
	lsr x6, x10, #63
	umulh x10, x27, x27
	adcs x3, x3, x5
	sub x5, x7, x4
	stp x1, x3, [x0, #448]
	adcs x1, x9, x14
	adc x3, x6, x10
	lsr x6, x24, #63
	stp x1, x3, [x0, #464]
	ldr x1, [x0, #208]
	subs x1, x1, x5
	sbcs x3, x16, x4
	stp x1, x3, [x0, #48]
	sbcs x1, x8, x6
	mul x3, x20, x20
	stp x3, x17, [x0, #384]
	sbcs x2, x2, x7
	stp x1, x2, [x0, #64]
	sbcs x1, x12, x7
	sbcs x2, x13, x7
	stp x1, x2, [x0, #80]
	umov x19, v22.d[1]
	ret
	.p2align 6
