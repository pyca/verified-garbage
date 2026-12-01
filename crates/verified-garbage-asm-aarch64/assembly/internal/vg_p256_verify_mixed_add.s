// The functions of `src/internal/vg_p256_verify_mixed_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_verify_mixed_add:
	mov v31.d[0], x30
	movz x7, #0, lsl #0
	ldr x1, [x0, #576]
	ldr x2, [x0, #584]
	orr x1, x1, x2
	ldr x2, [x0, #592]
	orr x1, x1, x2
	ldr x2, [x0, #600]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 20f
	ldr x1, [x0, #512]
	str x1, [x0, #864]
	ldr x1, [x0, #520]
	str x1, [x0, #872]
	ldr x1, [x0, #528]
	str x1, [x0, #880]
	ldr x1, [x0, #536]
	str x1, [x0, #888]
	ldr x1, [x0, #544]
	str x1, [x0, #928]
	ldr x1, [x0, #552]
	str x1, [x0, #936]
	ldr x1, [x0, #560]
	str x1, [x0, #944]
	ldr x1, [x0, #568]
	str x1, [x0, #952]
	ldr x1, [x0, #576]
	ldr x2, [x0, #584]
	mul x3, x1, x2
	ldr x4, [x0, #736]
	umulh x5, x4, x1
	movz x6, #1, lsl #0
	orr x7, x6, x6
	movk x7, #0, lsl #16
	mul x8, x4, x2
	mul x9, x1, x1
	umulh x10, x1, x1
	umulh x11, x1, x2
	mul x12, x4, x1
	ldr x13, [x0, #592]
	umulh x14, x4, x13
	umulh x15, x4, x2
	mul x16, x1, x13
	ldr x17, [x0, #600]
	mul x20, x4, x17
	umulh x21, x4, x17
	movk x7, #65535, lsl #32
	umulh x22, x1, x13
	mul x23, x1, x17
	mul x4, x4, x13
	adds x16, x11, x16
	movk x7, #65535, lsl #48
	lsl x24, x9, #32
	mul x25, x2, x2
	adcs x23, x23, x22
	umulh x26, x12, x7
	umulh x27, x1, x17
	mul x28, x2, x13
	umulh x30, x2, x13
	mul x11, x2, x17
	adcs x11, x27, x11
	umulh x22, x2, x17
	mul x27, x13, x17
	adcs x27, x27, x22
	umulh x22, x13, x17
	movz x6, #0, lsl #0
	adc x22, x22, x6
	adds x8, x8, x5
	adcs x4, x4, x15
	adcs x14, x20, x14
	adcs x21, x6, x21
	adds x28, x23, x28
	adcs x30, x11, x30
	adcs x27, x27, x6
	adc x22, x22, x6
	adds x3, x3, x3
	adcs x16, x16, x16
	adcs x28, x28, x28
	adcs x30, x30, x30
	adcs x27, x27, x27
	adcs x22, x22, x22
	adc x5, x6, x6
	adds x10, x3, x10
	adcs x16, x16, x25
	ldr x15, [x0, #744]
	mul x20, x15, x2
	umulh x23, x2, x2
	adcs x23, x28, x23
	mul x11, x13, x13
	adcs x30, x30, x11
	umulh x3, x13, x13
	adcs x27, x27, x3
	mul x25, x17, x17
	adcs x22, x22, x25
	umulh x28, x17, x17
	adc x28, x5, x28
	sub x11, x9, x24
	extr x3, x10, x9, #32
	adds x10, x10, x24
	adcs x16, x16, x3
	extr x25, x16, x10, #32
	adcs x23, x23, x25
	add x5, x23, x11
	extr x17, x5, x16, #32
	adcs x30, x30, x17
	lsr x2, x5, #32
	adcs x27, x27, x2
	adcs x22, x22, x6
	adc x28, x28, x6
	subs x24, x9, x24
	sbcs x3, x9, x3
	sbcs x25, x10, x25
	sbcs x17, x16, x17
	sbc x2, x5, x2
	adds x23, x23, x11
	adcs x3, x3, x10
	adcs x16, x25, x16
	adcs x5, x17, x5
	adc x2, x2, x6
	adds x3, x30, x3
	mul x24, x12, x7
	adcs x16, x27, x16
	mul x9, x15, x1
	adcs x5, x22, x5
	lsr x11, x12, #32
	adcs x2, x28, x2
	lsl x12, x12, #32
	umulh x23, x15, x1
	adc x10, x6, x6
	adds x8, x8, x12
	adcs x4, x4, x11
	mul x25, x15, x13
	adcs x14, x14, x24
	ldr x17, [x0, #584]
	umulh x30, x15, x17
	adcs x26, x21, x26
	ldr x27, [x0, #600]
	mul x22, x15, x27
	adcs x28, x6, x6
	adds x9, x8, x9
	adcs x20, x4, x20
	ldr x12, [x0, #752]
	mul x11, x12, x1
	adcs x25, x14, x25
	adcs x22, x26, x22
	lsl x24, x9, #32
	umulh x21, x15, x27
	adcs x21, x28, x21
	adds x20, x20, x23
	umulh x15, x15, x13
	lsr x8, x9, #32
	adcs x30, x25, x30
	mul x4, x12, x17
	adcs x22, x22, x15
	umulh x14, x12, x1
	adcs x21, x21, x6
	adds x20, x20, x24
	mul x26, x9, x7
	adcs x8, x30, x8
	umulh x28, x12, x13
	adcs x22, x22, x26
	umulh x9, x9, x7
	umulh x23, x12, x27
	adcs x21, x21, x9
	umulh x25, x12, x17
	adcs x15, x6, x6
	adds x11, x20, x11
	adcs x8, x8, x4
	mul x24, x12, x13
	adcs x24, x22, x24
	lsl x30, x11, #32
	mul x12, x12, x27
	adcs x12, x21, x12
	ldr x26, [x0, #760]
	mul x9, x26, x1
	adcs x23, x15, x23
	adds x8, x8, x14
	lsr x20, x11, #32
	adcs x24, x24, x25
	mul x4, x11, x7
	adcs x12, x12, x28
	umulh x1, x26, x1
	umulh x11, x11, x7
	mul x22, x26, x17
	adcs x23, x23, x6
	adds x30, x8, x30
	mul x21, x26, x27
	adcs x24, x24, x20
	umulh x27, x26, x27
	mul x15, x26, x13
	adcs x12, x12, x4
	adcs x23, x23, x11
	adcs x14, x6, x6
	adds x9, x30, x9
	adcs x22, x24, x22
	adcs x15, x12, x15
	adcs x21, x23, x21
	adcs x14, x14, x27
	movz x25, #1, lsl #0
	adds x28, x3, x25
	umulh x17, x26, x17
	ldr x8, [x0, #72]
	sbcs x20, x16, x8
	sbcs x4, x5, x6
	umulh x13, x26, x13
	ldr x11, [x0, #88]
	sbcs x30, x2, x11
	sbcs x10, x10, x6
	lsl x24, x9, #32
	csel x28, x28, x3, hs
	csel x16, x20, x16, hs
	csel x5, x4, x5, hs
	csel x30, x30, x2, hs
	adds x22, x22, x1
	adcs x15, x15, x17
	ldr x12, [x0, #704]
	umulh x23, x12, x28
	mul x27, x12, x28
	mul x26, x12, x16
	umulh x10, x12, x16
	adcs x13, x21, x13
	umulh x3, x12, x30
	mul x20, x12, x5
	adcs x14, x14, x6
	umulh x4, x12, x5
	adds x26, x26, x23
	lsl x2, x27, #32
	adcs x20, x20, x10
	umulh x1, x27, x7
	mul x12, x12, x30
	adcs x4, x12, x4
	lsr x17, x27, #32
	mul x27, x27, x7
	str x30, [x0, #824]
	str x16, [x0, #808]
	str x28, [x0, #800]
	str x5, [x0, #816]
	adcs x3, x6, x3
	adds x22, x22, x24
	lsr x21, x9, #32
	adcs x15, x15, x21
	umulh x23, x9, x7
	mul x9, x9, x7
	adcs x9, x13, x9
	ldr x10, [x0, #712]
	mul x12, x10, x28
	adcs x14, x14, x23
	mul x24, x10, x16
	mul x21, x10, x5
	mul x13, x10, x30
	umulh x23, x10, x30
	umulh x11, x10, x28
	umulh x8, x10, x16
	umulh x10, x10, x5
	ldr x25, [x0, #720]
	str x14, [x0, #7104]
	mul x14, x25, x28
	str x9, [x0, #7112]
	mul x9, x25, x16
	str x15, [x0, #7120]
	mul x15, x25, x5
	str x22, [x0, #7128]
	mul x22, x25, x30
	str x22, [x0, #7136]
	umulh x22, x25, x30
	str x22, [x0, #7144]
	umulh x22, x25, x28
	str x22, [x0, #7152]
	umulh x22, x25, x16
	umulh x25, x25, x5
	str x25, [x0, #7160]
	ldr x25, [x0, #728]
	str x22, [x0, #7168]
	mul x22, x25, x28
	str x22, [x0, #7176]
	mul x22, x25, x16
	str x22, [x0, #7184]
	mul x22, x25, x5
	str x22, [x0, #7192]
	mul x22, x25, x30
	str x22, [x0, #7200]
	umulh x22, x25, x30
	umulh x30, x25, x28
	umulh x28, x25, x16
	umulh x25, x25, x5
	adcs x5, x6, x6
	adds x26, x26, x2
	adcs x20, x20, x17
	adcs x4, x4, x27
	adcs x1, x3, x1
	adcs x2, x6, x6
	adds x12, x26, x12
	adcs x24, x20, x24
	adcs x21, x4, x21
	adcs x13, x1, x13
	adcs x23, x2, x23
	adds x24, x24, x11
	adcs x8, x21, x8
	adcs x13, x13, x10
	adcs x23, x23, x6
	lsl x17, x12, #32
	adds x24, x24, x17
	lsr x27, x12, #32
	adcs x27, x8, x27
	mul x3, x12, x7
	adcs x13, x13, x3
	umulh x12, x12, x7
	adcs x23, x23, x12
	adcs x26, x6, x6
	adds x14, x24, x14
	adcs x27, x27, x9
	adcs x15, x13, x15
	ldr x20, [x0, #7136]
	adcs x20, x23, x20
	ldr x4, [x0, #7144]
	adcs x4, x26, x4
	ldr x1, [x0, #7152]
	adds x27, x27, x1
	ldr x2, [x0, #7168]
	adcs x15, x15, x2
	ldr x11, [x0, #7160]
	adcs x20, x20, x11
	adcs x4, x4, x6
	lsl x21, x14, #32
	adds x21, x27, x21
	lsr x10, x14, #32
	adcs x15, x15, x10
	mul x17, x14, x7
	adcs x20, x20, x17
	umulh x14, x14, x7
	adcs x4, x4, x14
	adcs x8, x6, x6
	ldr x3, [x0, #7176]
	adds x3, x21, x3
	ldr x12, [x0, #7184]
	adcs x12, x15, x12
	ldr x24, [x0, #7192]
	adcs x24, x20, x24
	ldr x9, [x0, #7200]
	adcs x9, x4, x9
	adcs x8, x8, x22
	ldr x13, [x0, #7128]
	movz x23, #1, lsl #0
	adds x26, x13, x23
	lsl x1, x3, #32
	lsr x2, x3, #32
	mul x11, x3, x7
	umulh x3, x3, x7
	ldr x27, [x0, #7120]
	ldr x10, [x0, #72]
	sbcs x17, x27, x10
	ldr x14, [x0, #7112]
	sbcs x21, x14, x6
	ldr x15, [x0, #7104]
	ldr x20, [x0, #88]
	sbcs x4, x15, x20
	sbcs x5, x5, x6
	csel x26, x26, x13, hs
	csel x27, x17, x27, hs
	csel x14, x21, x14, hs
	csel x4, x4, x15, hs
	adds x12, x12, x30
	adcs x24, x24, x28
	adcs x25, x9, x25
	ldr x22, [x0, #800]
	umulh x5, x26, x22
	mul x13, x26, x22
	adcs x8, x8, x6
	adds x12, x12, x1
	ldr x17, [x0, #824]
	umulh x21, x26, x17
	adcs x24, x24, x2
	umulh x15, x26, x16
	adcs x11, x25, x11
	ldr x30, [x0, #816]
	mul x28, x26, x30
	adcs x8, x8, x3
	mul x9, x26, x16
	adcs x1, x6, x6
	adds x9, x9, x5
	adcs x28, x28, x15
	lsl x2, x13, #32
	mul x25, x26, x17
	umulh x26, x26, x30
	adcs x25, x25, x26
	adcs x21, x6, x21
	adds x9, x9, x2
	umulh x3, x13, x7
	lsr x5, x13, #32
	adcs x28, x28, x5
	mul x13, x13, x7
	adcs x25, x25, x13
	mul x15, x27, x22
	adcs x21, x21, x3
	umulh x26, x27, x22
	adcs x2, x6, x6
	adds x9, x9, x15
	mul x5, x27, x16
	adcs x28, x28, x5
	mul x13, x27, x30
	adcs x25, x25, x13
	mul x3, x27, x17
	adcs x21, x21, x3
	umulh x15, x27, x17
	adcs x15, x2, x15
	adds x28, x28, x26
	umulh x5, x27, x16
	adcs x25, x25, x5
	umulh x13, x14, x22
	umulh x27, x27, x30
	adcs x27, x21, x27
	mul x3, x9, x7
	adcs x15, x15, x6
	adds x2, x12, x23
	sbcs x26, x24, x10
	sbcs x5, x11, x6
	sbcs x21, x8, x20
	sbcs x1, x1, x6
	csel x12, x2, x12, hs
	csel x24, x26, x24, hs
	csel x11, x5, x11, hs
	csel x21, x21, x8, hs
	lsl x1, x9, #32
	adds x28, x28, x1
	umulh x2, x14, x16
	lsr x26, x9, #32
	adcs x25, x25, x26
	adcs x3, x27, x3
	umulh x9, x9, x7
	mul x5, x14, x22
	adcs x15, x15, x9
	umulh x8, x14, x30
	adcs x1, x6, x6
	adds x28, x28, x5
	mul x26, x14, x16
	adcs x25, x25, x26
	mul x27, x14, x30
	adcs x3, x3, x27
	mul x9, x14, x17
	adcs x9, x15, x9
	umulh x14, x14, x17
	adcs x14, x1, x14
	mul x5, x4, x22
	adds x25, x25, x13
	lsl x26, x28, #32
	adcs x2, x3, x2
	mul x27, x28, x7
	adcs x9, x9, x8
	mul x15, x4, x16
	umulh x22, x4, x22
	umulh x16, x4, x16
	adcs x14, x14, x6
	adds x25, x25, x26
	mul x1, x4, x30
	umulh x30, x4, x30
	lsr x13, x28, #32
	adcs x13, x2, x13
	adcs x9, x9, x27
	umulh x28, x28, x7
	umulh x3, x4, x17
	mul x4, x4, x17
	adcs x14, x14, x28
	adcs x8, x6, x6
	adds x5, x25, x5
	lsl x26, x5, #32
	mul x2, x5, x7
	adcs x13, x13, x15
	lsr x27, x5, #32
	umulh x5, x5, x7
	adcs x1, x9, x1
	adcs x4, x14, x4
	adcs x3, x8, x3
	adds x22, x13, x22
	adcs x1, x1, x16
	adcs x4, x4, x30
	adcs x3, x3, x6
	adds x26, x22, x26
	adcs x1, x1, x27
	adcs x4, x4, x2
	adcs x3, x3, x5
	adcs x17, x6, x6
	adds x23, x26, x23
	sbcs x10, x1, x10
	sbcs x28, x4, x6
	sbcs x20, x3, x20
	sbcs x17, x17, x6
	csel x23, x23, x26, hs
	csel x1, x10, x1, hs
	csel x3, x20, x3, hs
	csel x4, x28, x4, hs
	ldr x25, [x0, #864]
	subs x25, x12, x25
	ldr x15, [x0, #872]
	sbcs x15, x24, x15
	ldr x7, [x0, #880]
	sbcs x7, x11, x7
	ldr x9, [x0, #888]
	sbcs x9, x21, x9
	sbc x14, x6, x6
	ldr x8, [x0, #928]
	subs x23, x23, x8
	ldr x13, [x0, #936]
	sbcs x1, x1, x13
	ldr x16, [x0, #944]
	sbcs x4, x4, x16
	lsr x30, x14, #32
	lsl x22, x14, #32
	ldr x27, [x0, #952]
	sbcs x3, x3, x27
	sub x22, x22, x14
	sbc x2, x6, x6
	adds x25, x25, x14
	adcs x15, x15, x30
	str x25, [x0, #896]
	adcs x7, x7, x6
	str x15, [x0, #904]
	lsr x5, x2, #32
	lsl x17, x2, #32
	adc x9, x9, x22
	adds x23, x23, x2
	str x7, [x0, #912]
	adcs x1, x1, x5
	sub x17, x17, x2
	str x23, [x0, #960]
	str x9, [x0, #920]
	adcs x4, x4, x6
	str x1, [x0, #968]
	adc x3, x3, x17
	str x4, [x0, #976]
	str x3, [x0, #984]
	movz x7, #0, lsl #0
	ldr x1, [x0, #896]
	ldr x2, [x0, #904]
	orr x1, x1, x2
	ldr x2, [x0, #912]
	orr x1, x1, x2
	ldr x2, [x0, #920]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 22f
	ldr x1, [x0, #896]
	ldr x2, [x0, #904]
	mul x3, x1, x2
	umulh x4, x1, x1
	umulh x5, x1, x2
	ldr x6, [x0, #912]
	mul x7, x1, x6
	mul x8, x1, x1
	umulh x9, x1, x6
	mul x10, x2, x2
	ldr x11, [x0, #920]
	mul x12, x1, x11
	mul x13, x2, x6
	umulh x14, x2, x2
	umulh x15, x1, x11
	umulh x16, x2, x6
	mul x17, x2, x11
	umulh x20, x2, x11
	lsl x21, x8, #32
	mul x22, x6, x11
	umulh x23, x6, x11
	adds x7, x5, x7
	mul x24, x6, x6
	sub x25, x8, x21
	adcs x12, x12, x9
	umulh x26, x6, x6
	adcs x17, x15, x17
	mul x27, x11, x11
	adcs x22, x22, x20
	umulh x28, x11, x11
	movz x30, #0, lsl #0
	adc x23, x23, x30
	adds x13, x12, x13
	movz x5, #1, lsl #0
	orr x9, x5, x5
	movk x9, #0, lsl #16
	adcs x16, x17, x16
	movk x9, #65535, lsl #32
	adcs x22, x22, x30
	movk x9, #65535, lsl #48
	adc x23, x23, x30
	adds x3, x3, x3
	adcs x7, x7, x7
	adcs x13, x13, x13
	adcs x16, x16, x16
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x15, x30, x30
	adds x4, x3, x4
	extr x20, x4, x8, #32
	adcs x7, x7, x10
	adcs x14, x13, x14
	adcs x16, x16, x24
	adcs x22, x22, x26
	adcs x23, x23, x27
	adc x28, x15, x28
	adds x4, x4, x21
	adcs x7, x7, x20
	extr x12, x7, x4, #32
	adcs x14, x14, x12
	add x17, x14, x25
	extr x3, x17, x7, #32
	lsr x10, x17, #32
	adcs x16, x16, x3
	adcs x22, x22, x10
	adcs x23, x23, x30
	adc x28, x28, x30
	subs x21, x8, x21
	sbcs x20, x8, x20
	sbcs x12, x4, x12
	sbcs x3, x7, x3
	sbc x10, x17, x10
	adds x14, x14, x25
	adcs x20, x20, x4
	adcs x7, x12, x7
	adcs x17, x3, x17
	adc x10, x10, x30
	adds x20, x16, x20
	adcs x7, x22, x7
	adcs x17, x23, x17
	adcs x10, x28, x10
	adc x13, x30, x30
	adds x24, x20, x5
	ldr x26, [x0, #72]
	sbcs x27, x7, x26
	sbcs x15, x17, x30
	ldr x21, [x0, #88]
	sbcs x8, x10, x21
	sbcs x13, x13, x30
	csel x24, x24, x20, hs
	csel x7, x27, x7, hs
	csel x17, x15, x17, hs
	csel x8, x8, x10, hs
	umulh x25, x24, x1
	mul x14, x24, x1
	mul x4, x24, x2
	umulh x12, x24, x2
	mul x3, x24, x6
	umulh x16, x24, x6
	mul x22, x24, x11
	umulh x23, x24, x11
	mul x28, x7, x1
	mul x13, x7, x2
	umulh x20, x7, x1
	adds x4, x4, x25
	mul x27, x7, x6
	adcs x3, x3, x12
	umulh x15, x7, x2
	adcs x22, x22, x16
	mul x10, x7, x11
	str x24, [x0, #800]
	str x7, [x0, #808]
	str x17, [x0, #816]
	str x8, [x0, #824]
	adcs x23, x30, x23
	lsl x25, x14, #32
	adds x4, x4, x25
	lsr x12, x14, #32
	adcs x3, x3, x12
	mul x16, x14, x9
	adcs x22, x22, x16
	umulh x14, x14, x9
	adcs x23, x23, x14
	umulh x25, x7, x11
	adcs x12, x30, x30
	adds x28, x4, x28
	adcs x3, x3, x13
	umulh x16, x7, x6
	adcs x22, x22, x27
	ldr x14, [x0, #864]
	umulh x4, x14, x24
	adcs x23, x23, x10
	adcs x25, x12, x25
	mul x13, x17, x1
	adds x3, x3, x20
	mul x27, x14, x24
	adcs x22, x22, x15
	mul x10, x14, x7
	adcs x16, x23, x16
	umulh x12, x14, x7
	adcs x25, x25, x30
	adds x4, x10, x4
	mul x20, x17, x2
	lsl x15, x28, #32
	lsr x23, x28, #32
	mul x10, x28, x9
	umulh x28, x28, x9
	mul x7, x17, x6
	mul x24, x17, x11
	umulh x21, x17, x11
	umulh x26, x17, x1
	umulh x5, x17, x2
	str x4, [x0, #7104]
	umulh x4, x17, x6
	str x27, [x0, #7112]
	mul x27, x8, x1
	str x27, [x0, #7120]
	mul x27, x8, x2
	str x27, [x0, #7128]
	mul x27, x8, x6
	str x27, [x0, #7136]
	mul x27, x8, x11
	str x27, [x0, #7144]
	umulh x27, x8, x11
	umulh x11, x8, x1
	umulh x1, x8, x2
	umulh x2, x8, x6
	mul x6, x14, x17
	adcs x12, x6, x12
	mul x6, x14, x8
	str x12, [x0, #7152]
	umulh x12, x14, x17
	adcs x6, x6, x12
	umulh x14, x14, x8
	adcs x14, x30, x14
	adds x3, x3, x15
	adcs x22, x22, x23
	adcs x10, x16, x10
	adcs x25, x25, x28
	adcs x12, x30, x30
	adds x13, x3, x13
	adcs x20, x22, x20
	adcs x10, x10, x7
	adcs x24, x25, x24
	adcs x21, x12, x21
	adds x20, x20, x26
	adcs x5, x10, x5
	adcs x24, x24, x4
	adcs x21, x21, x30
	lsl x15, x13, #32
	adds x20, x20, x15
	lsr x23, x13, #32
	adcs x23, x5, x23
	mul x16, x13, x9
	adcs x24, x24, x16
	umulh x13, x13, x9
	adcs x21, x21, x13
	adcs x28, x30, x30
	ldr x3, [x0, #7120]
	adds x3, x20, x3
	ldr x22, [x0, #7128]
	adcs x23, x23, x22
	ldr x7, [x0, #7136]
	adcs x7, x24, x7
	ldr x25, [x0, #7144]
	adcs x25, x21, x25
	adcs x27, x28, x27
	adds x11, x23, x11
	adcs x7, x7, x1
	adcs x25, x25, x2
	ldr x12, [x0, #960]
	ldr x26, [x0, #968]
	mul x10, x12, x26
	adcs x27, x27, x30
	lsl x4, x3, #32
	adds x4, x11, x4
	lsr x15, x3, #32
	adcs x7, x7, x15
	mul x5, x3, x9
	adcs x25, x25, x5
	umulh x3, x3, x9
	adcs x27, x27, x3
	adcs x16, x30, x30
	movz x13, #1, lsl #0
	adds x20, x4, x13
	ldr x22, [x0, #72]
	sbcs x24, x7, x22
	sbcs x21, x25, x30
	ldr x28, [x0, #88]
	sbcs x23, x27, x28
	sbcs x16, x16, x30
	csel x20, x20, x4, hs
	csel x7, x24, x7, hs
	csel x25, x21, x25, hs
	csel x27, x23, x27, hs
	str x20, [x0, #832]
	str x7, [x0, #840]
	str x25, [x0, #848]
	str x27, [x0, #856]
	ldr x1, [x0, #7112]
	lsl x2, x1, #32
	ldr x11, [x0, #7104]
	adds x11, x11, x2
	lsr x15, x1, #32
	ldr x5, [x0, #7152]
	adcs x15, x5, x15
	mul x3, x1, x9
	adcs x6, x6, x3
	umulh x1, x1, x9
	adcs x14, x14, x1
	adcs x16, x30, x30
	ldr x4, [x0, #872]
	ldr x24, [x0, #800]
	mul x21, x4, x24
	adds x21, x11, x21
	ldr x23, [x0, #808]
	mul x2, x4, x23
	adcs x2, x15, x2
	mul x5, x4, x17
	adcs x5, x6, x5
	mul x3, x4, x8
	adcs x3, x14, x3
	umulh x1, x4, x8
	adcs x1, x16, x1
	umulh x11, x4, x24
	adds x2, x2, x11
	umulh x15, x4, x23
	adcs x5, x5, x15
	umulh x4, x4, x17
	adcs x3, x3, x4
	adcs x1, x1, x30
	lsl x6, x21, #32
	adds x2, x2, x6
	lsr x14, x21, #32
	adcs x5, x5, x14
	mul x16, x21, x9
	adcs x3, x3, x16
	umulh x21, x21, x9
	adcs x1, x1, x21
	adcs x11, x30, x30
	ldr x15, [x0, #880]
	mul x4, x15, x24
	adds x4, x2, x4
	mul x6, x15, x23
	adcs x6, x5, x6
	mul x14, x15, x17
	adcs x14, x3, x14
	mul x16, x15, x8
	adcs x1, x1, x16
	umulh x21, x15, x8
	adcs x21, x11, x21
	umulh x2, x15, x24
	adds x6, x6, x2
	umulh x5, x15, x23
	adcs x14, x14, x5
	umulh x15, x15, x17
	adcs x1, x1, x15
	adcs x21, x21, x30
	lsl x3, x4, #32
	adds x6, x6, x3
	lsr x16, x4, #32
	adcs x14, x14, x16
	mul x11, x4, x9
	adcs x11, x1, x11
	umulh x4, x4, x9
	adcs x21, x21, x4
	adcs x2, x30, x30
	ldr x5, [x0, #888]
	mul x15, x5, x24
	adds x15, x6, x15
	umulh x24, x5, x24
	mul x3, x5, x23
	adcs x3, x14, x3
	umulh x23, x5, x23
	mul x16, x5, x17
	adcs x16, x11, x16
	umulh x17, x5, x17
	mul x1, x5, x8
	umulh x5, x5, x8
	adcs x1, x21, x1
	adcs x5, x2, x5
	adds x24, x3, x24
	umulh x4, x12, x12
	adcs x16, x16, x23
	umulh x6, x12, x26
	adcs x1, x1, x17
	ldr x14, [x0, #976]
	mul x11, x12, x14
	adcs x5, x5, x30
	adds x11, x6, x11
	lsl x8, x15, #32
	lsr x21, x15, #32
	mul x2, x15, x9
	umulh x15, x15, x9
	umulh x3, x12, x14
	ldr x23, [x0, #984]
	mul x17, x12, x23
	adcs x3, x17, x3
	umulh x6, x12, x23
	mul x17, x26, x14
	str x9, [x0, #7112]
	umulh x9, x26, x14
	mul x27, x26, x23
	adcs x27, x6, x27
	umulh x6, x26, x23
	mul x25, x14, x23
	adcs x25, x25, x6
	umulh x6, x14, x23
	adc x6, x6, x30
	adds x8, x24, x8
	adcs x16, x16, x21
	adcs x1, x1, x2
	adcs x5, x5, x15
	adcs x24, x30, x30
	adds x17, x3, x17
	adcs x9, x27, x9
	adcs x25, x25, x30
	adc x6, x6, x30
	adds x10, x10, x10
	adcs x11, x11, x11
	adcs x17, x17, x17
	adcs x9, x9, x9
	adcs x25, x25, x25
	adcs x6, x6, x6
	adc x21, x30, x30
	adds x10, x10, x4
	mul x2, x12, x12
	mul x15, x26, x26
	adcs x15, x11, x15
	umulh x3, x26, x26
	adcs x17, x17, x3
	mul x27, x14, x14
	adcs x27, x9, x27
	umulh x4, x14, x14
	adcs x25, x25, x4
	mul x11, x23, x23
	adcs x6, x6, x11
	umulh x3, x23, x23
	adc x21, x21, x3
	adds x9, x8, x13
	sbcs x4, x16, x22
	sbcs x11, x1, x30
	sbcs x3, x5, x28
	sbcs x24, x24, x30
	csel x9, x9, x8, hs
	csel x16, x4, x16, hs
	csel x1, x11, x1, hs
	csel x5, x3, x5, hs
	str x9, [x0, #864]
	str x16, [x0, #872]
	str x1, [x0, #880]
	str x5, [x0, #888]
	lsl x24, x2, #32
	sub x8, x2, x24
	extr x4, x10, x2, #32
	adds x10, x10, x24
	adcs x15, x15, x4
	extr x11, x15, x10, #32
	adcs x17, x17, x11
	add x3, x17, x8
	extr x23, x3, x15, #32
	adcs x27, x27, x23
	lsr x14, x3, #32
	adcs x25, x25, x14
	adcs x6, x6, x30
	adc x21, x21, x30
	subs x24, x2, x24
	sbcs x4, x2, x4
	sbcs x11, x10, x11
	sbcs x23, x15, x23
	sbc x14, x3, x14
	adds x17, x17, x8
	adcs x4, x4, x10
	adcs x11, x11, x15
	adcs x3, x23, x3
	adc x14, x14, x30
	adds x4, x27, x4
	adcs x11, x25, x11
	adcs x3, x6, x3
	adcs x14, x21, x14
	adc x24, x30, x30
	adds x2, x4, x13
	sbcs x8, x11, x22
	sbcs x17, x3, x30
	sbcs x10, x14, x28
	sbcs x24, x24, x30
	csel x4, x2, x4, hs
	csel x8, x8, x11, hs
	csel x17, x17, x3, hs
	csel x10, x10, x14, hs
	subs x4, x4, x20
	sbcs x8, x8, x7
	ldr x15, [x0, #848]
	sbcs x17, x17, x15
	ldr x23, [x0, #856]
	sbcs x10, x10, x23
	sbc x27, x30, x30
	adds x4, x4, x27
	lsr x25, x27, #32
	adcs x8, x8, x25
	adcs x17, x17, x30
	lsl x6, x27, #32
	sub x6, x6, x27
	adc x6, x10, x6
	subs x4, x4, x9
	sbcs x8, x8, x16
	sbcs x17, x17, x1
	sbcs x6, x6, x5
	sbc x21, x30, x30
	adds x4, x4, x21
	lsr x24, x21, #32
	adcs x24, x8, x24
	adcs x17, x17, x30
	lsl x2, x21, #32
	sub x2, x2, x21
	adc x6, x6, x2
	subs x4, x4, x9
	sbcs x24, x24, x16
	sbcs x17, x17, x1
	sbcs x6, x6, x5
	sbc x11, x30, x30
	adds x4, x4, x11
	str x4, [x0, #608]
	lsr x3, x11, #32
	adcs x24, x24, x3
	adcs x17, x17, x30
	str x24, [x0, #616]
	str x17, [x0, #624]
	lsl x14, x11, #32
	sub x14, x14, x11
	adc x14, x6, x14
	subs x4, x9, x4
	sbcs x24, x16, x24
	ldr x25, [x0, #928]
	umulh x27, x25, x20
	sbcs x17, x1, x17
	sbcs x5, x5, x14
	str x14, [x0, #632]
	mul x10, x25, x20
	sbc x8, x30, x30
	adds x4, x4, x8
	lsr x21, x8, #32
	adcs x21, x24, x21
	adcs x17, x17, x30
	lsl x2, x8, #32
	sub x2, x2, x8
	adc x5, x5, x2
	mul x3, x12, x4
	mul x11, x12, x21
	mul x6, x12, x17
	mul x9, x12, x5
	umulh x16, x12, x4
	adds x11, x11, x16
	umulh x1, x12, x21
	adcs x6, x6, x1
	umulh x14, x12, x17
	adcs x14, x9, x14
	umulh x12, x12, x5
	adcs x12, x30, x12
	lsl x24, x3, #32
	adds x11, x11, x24
	lsr x8, x3, #32
	adcs x6, x6, x8
	ldr x2, [x0, #7112]
	mul x16, x3, x2
	adcs x14, x14, x16
	umulh x3, x3, x2
	adcs x3, x12, x3
	adcs x1, x30, x30
	mul x9, x26, x4
	adds x11, x11, x9
	mul x24, x26, x21
	adcs x6, x6, x24
	mul x8, x26, x17
	adcs x14, x14, x8
	mul x16, x26, x5
	adcs x16, x3, x16
	umulh x12, x26, x5
	adcs x12, x1, x12
	umulh x9, x26, x4
	adds x6, x6, x9
	umulh x24, x26, x21
	adcs x14, x14, x24
	umulh x26, x26, x17
	adcs x16, x16, x26
	adcs x12, x12, x30
	lsl x8, x11, #32
	adds x6, x6, x8
	lsr x3, x11, #32
	adcs x14, x14, x3
	mul x1, x11, x2
	adcs x1, x16, x1
	umulh x11, x11, x2
	adcs x12, x12, x11
	adcs x9, x30, x30
	ldr x24, [x0, #976]
	mul x26, x24, x4
	adds x26, x6, x26
	mul x8, x24, x21
	adcs x8, x14, x8
	mul x3, x24, x17
	adcs x3, x1, x3
	mul x16, x24, x5
	adcs x16, x12, x16
	umulh x11, x24, x5
	adcs x11, x9, x11
	umulh x6, x24, x4
	adds x8, x8, x6
	umulh x14, x24, x21
	adcs x3, x3, x14
	umulh x24, x24, x17
	adcs x16, x16, x24
	adcs x11, x11, x30
	lsl x1, x26, #32
	adds x8, x8, x1
	lsr x12, x26, #32
	adcs x12, x3, x12
	mul x9, x26, x2
	adcs x16, x16, x9
	umulh x26, x26, x2
	adcs x11, x11, x26
	adcs x6, x30, x30
	ldr x14, [x0, #984]
	mul x24, x14, x4
	adds x24, x8, x24
	umulh x4, x14, x4
	mul x1, x14, x21
	adcs x1, x12, x1
	umulh x21, x14, x21
	mul x3, x14, x17
	adcs x3, x16, x3
	umulh x17, x14, x17
	mul x9, x14, x5
	umulh x5, x14, x5
	adcs x9, x11, x9
	adcs x5, x6, x5
	adds x1, x1, x4
	mul x26, x25, x7
	adcs x3, x3, x21
	umulh x8, x25, x7
	adcs x9, x9, x17
	mul x12, x25, x15
	adcs x5, x5, x30
	adds x27, x26, x27
	umulh x16, x25, x15
	adcs x12, x12, x8
	mul x14, x25, x23
	adcs x14, x14, x16
	umulh x25, x25, x23
	lsl x11, x10, #32
	adcs x25, x30, x25
	adds x27, x27, x11
	ldr x6, [x0, #936]
	mul x4, x6, x20
	lsl x21, x24, #32
	lsr x17, x24, #32
	mul x26, x24, x2
	umulh x24, x24, x2
	lsr x8, x10, #32
	adcs x12, x12, x8
	mul x16, x10, x2
	adcs x14, x14, x16
	umulh x10, x10, x2
	adcs x25, x25, x10
	adcs x11, x30, x30
	adds x27, x27, x4
	mul x8, x6, x7
	adcs x8, x12, x8
	mul x16, x6, x15
	adcs x16, x14, x16
	mul x10, x6, x23
	adcs x10, x25, x10
	umulh x4, x6, x23
	adcs x11, x11, x4
	adds x21, x1, x21
	adcs x3, x3, x17
	adcs x9, x9, x26
	adcs x5, x5, x24
	umulh x12, x6, x20
	adcs x14, x30, x30
	adds x8, x8, x12
	umulh x25, x6, x7
	adcs x16, x16, x25
	umulh x6, x6, x15
	adcs x10, x10, x6
	lsl x4, x27, #32
	adcs x11, x11, x30
	adds x8, x8, x4
	ldr x1, [x0, #944]
	mul x17, x1, x20
	lsr x26, x27, #32
	adcs x16, x16, x26
	mul x24, x27, x2
	adcs x10, x10, x24
	umulh x27, x27, x2
	adcs x27, x11, x27
	adcs x12, x30, x30
	adds x17, x8, x17
	mul x25, x1, x7
	adcs x25, x16, x25
	mul x6, x1, x15
	adcs x6, x10, x6
	mul x4, x1, x23
	adcs x4, x27, x4
	umulh x26, x1, x23
	adcs x26, x12, x26
	adds x24, x21, x13
	sbcs x11, x3, x22
	sbcs x8, x9, x30
	sbcs x16, x5, x28
	sbcs x14, x14, x30
	csel x21, x24, x21, hs
	csel x3, x11, x3, hs
	csel x9, x8, x9, hs
	csel x5, x16, x5, hs
	umulh x10, x1, x20
	adds x25, x25, x10
	umulh x27, x1, x7
	adcs x27, x6, x27
	ldr x12, [x0, #576]
	ldr x14, [x0, #896]
	umulh x24, x12, x14
	umulh x1, x1, x15
	adcs x4, x4, x1
	adcs x26, x26, x30
	lsl x11, x17, #32
	adds x25, x25, x11
	lsr x8, x17, #32
	adcs x8, x27, x8
	mul x16, x17, x2
	adcs x4, x4, x16
	umulh x17, x17, x2
	adcs x26, x26, x17
	mul x10, x12, x14
	adcs x6, x30, x30
	ldr x1, [x0, #952]
	mul x11, x1, x20
	adds x11, x25, x11
	umulh x20, x1, x20
	mul x27, x1, x7
	adcs x8, x8, x27
	umulh x7, x1, x7
	mul x16, x1, x15
	adcs x16, x4, x16
	umulh x15, x1, x15
	mul x17, x1, x23
	umulh x23, x1, x23
	adcs x17, x26, x17
	adcs x23, x6, x23
	adds x8, x8, x20
	ldr x25, [x0, #904]
	mul x27, x12, x25
	adcs x16, x16, x7
	umulh x4, x12, x25
	adcs x17, x17, x15
	ldr x1, [x0, #912]
	mul x26, x12, x1
	adcs x23, x23, x30
	adds x27, x27, x24
	umulh x6, x12, x1
	adcs x4, x26, x4
	ldr x20, [x0, #920]
	mul x7, x12, x20
	adcs x6, x7, x6
	umulh x12, x12, x20
	lsl x15, x10, #32
	adcs x12, x30, x12
	adds x27, x27, x15
	ldr x24, [x0, #584]
	mul x26, x24, x14
	lsl x7, x11, #32
	lsr x15, x11, #32
	str x5, [x0, #7152]
	mul x5, x11, x2
	umulh x11, x11, x2
	lsr x28, x10, #32
	adcs x4, x4, x28
	mul x28, x10, x2
	adcs x6, x6, x28
	umulh x10, x10, x2
	adcs x12, x12, x10
	adcs x28, x30, x30
	adds x26, x27, x26
	mul x10, x24, x25
	adcs x10, x4, x10
	mul x27, x24, x1
	adcs x6, x6, x27
	mul x4, x24, x20
	adcs x4, x12, x4
	umulh x27, x24, x20
	adcs x27, x28, x27
	adds x7, x8, x7
	adcs x16, x16, x15
	adcs x17, x17, x5
	adcs x23, x23, x11
	umulh x12, x24, x14
	adcs x28, x30, x30
	adds x10, x10, x12
	umulh x8, x24, x25
	adcs x6, x6, x8
	umulh x24, x24, x1
	adcs x4, x4, x24
	lsl x15, x26, #32
	adcs x27, x27, x30
	adds x10, x10, x15
	ldr x5, [x0, #592]
	mul x11, x5, x14
	lsr x12, x26, #32
	adcs x12, x6, x12
	mul x8, x26, x2
	adcs x4, x4, x8
	umulh x26, x26, x2
	adcs x27, x27, x26
	adcs x24, x30, x30
	adds x11, x10, x11
	mul x15, x5, x25
	adcs x15, x12, x15
	mul x6, x5, x1
	adcs x6, x4, x6
	mul x8, x5, x20
	adcs x8, x27, x8
	umulh x26, x5, x20
	adcs x26, x24, x26
	adds x10, x7, x13
	sbcs x12, x16, x22
	sbcs x4, x17, x30
	ldr x27, [x0, #88]
	sbcs x24, x23, x27
	sbcs x28, x28, x30
	csel x7, x10, x7, hs
	csel x16, x12, x16, hs
	csel x17, x4, x17, hs
	csel x23, x24, x23, hs
	umulh x28, x5, x14
	adds x15, x15, x28
	umulh x10, x5, x25
	adcs x6, x6, x10
	umulh x5, x5, x1
	lsl x12, x11, #32
	adcs x8, x8, x5
	ldr x4, [x0, #600]
	mul x24, x4, x14
	umulh x14, x4, x14
	str x7, [x0, #928]
	str x16, [x0, #936]
	str x17, [x0, #944]
	str x23, [x0, #952]
	adcs x26, x26, x30
	adds x15, x15, x12
	lsr x28, x11, #32
	adcs x6, x6, x28
	mul x10, x11, x2
	adcs x8, x8, x10
	umulh x11, x11, x2
	adcs x26, x26, x11
	mul x5, x4, x25
	umulh x25, x4, x25
	adcs x12, x30, x30
	subs x7, x21, x7
	sbcs x3, x3, x16
	mul x28, x4, x1
	sbcs x9, x9, x17
	umulh x1, x4, x1
	mul x10, x4, x20
	umulh x20, x4, x20
	ldr x11, [x0, #7152]
	sbcs x23, x11, x23
	sbc x21, x30, x30
	adds x24, x15, x24
	adcs x5, x6, x5
	lsl x16, x24, #32
	lsr x17, x24, #32
	mul x4, x24, x2
	umulh x24, x24, x2
	adcs x28, x8, x28
	adcs x26, x26, x10
	lsr x11, x21, #32
	lsl x15, x21, #32
	adcs x20, x12, x20
	adds x5, x5, x14
	adcs x28, x28, x25
	adcs x26, x26, x1
	sub x15, x15, x21
	adcs x20, x20, x30
	adds x5, x5, x16
	adcs x28, x28, x17
	adcs x4, x26, x4
	adcs x20, x20, x24
	adcs x6, x30, x30
	adds x21, x7, x21
	adcs x11, x3, x11
	str x21, [x0, #640]
	adcs x9, x9, x30
	str x11, [x0, #648]
	adc x23, x23, x15
	adds x13, x5, x13
	sbcs x22, x28, x22
	str x9, [x0, #656]
	sbcs x2, x4, x30
	str x23, [x0, #664]
	sbcs x27, x20, x27
	sbcs x6, x6, x30
	csel x5, x13, x5, hs
	csel x28, x22, x28, hs
	csel x2, x2, x4, hs
	csel x27, x27, x20, hs
	str x5, [x0, #672]
	str x28, [x0, #680]
	str x2, [x0, #688]
	str x27, [x0, #696]
	b 23f
22:
	movz x7, #0, lsl #0
	ldr x1, [x0, #960]
	ldr x2, [x0, #968]
	orr x1, x1, x2
	ldr x2, [x0, #976]
	orr x1, x1, x2
	ldr x2, [x0, #984]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 24f
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #608]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #616]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #624]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #632]
	movz x1, #1, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #640]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #648]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #656]
	movz x1, #65534, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #664]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #672]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #680]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #688]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #696]
	b 25f
24:
	mov v29.d[0], x30
	add x14, x0, #576
	add x15, x0, #576
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #544
	add x15, x0, #544
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #832]
	adds x8, x8, x2
	ldr x2, [x0, #840]
	adcs x9, x9, x2
	ldr x2, [x0, #848]
	adcs x10, x10, x2
	ldr x2, [x0, #856]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	add x14, x0, #512
	add x15, x0, #832
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #800]
	subs x8, x8, x2
	ldr x2, [x0, #808]
	sbcs x9, x9, x2
	ldr x2, [x0, #816]
	sbcs x10, x10, x2
	ldr x2, [x0, #824]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #800]
	adds x8, x8, x2
	ldr x2, [x0, #808]
	adcs x9, x9, x2
	ldr x2, [x0, #816]
	adcs x10, x10, x2
	ldr x2, [x0, #824]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	add x14, x0, #896
	add x15, x0, #608
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #896]
	adds x8, x8, x2
	ldr x2, [x0, #904]
	adcs x9, x9, x2
	ldr x2, [x0, #912]
	adcs x10, x10, x2
	ldr x2, [x0, #920]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #896]
	adds x8, x8, x2
	ldr x2, [x0, #904]
	adcs x9, x9, x2
	ldr x2, [x0, #912]
	adcs x10, x10, x2
	ldr x2, [x0, #920]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x2, [x0, #864]
	adds x8, x8, x2
	ldr x2, [x0, #872]
	adcs x9, x9, x2
	ldr x2, [x0, #880]
	adcs x10, x10, x2
	ldr x2, [x0, #888]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	add x14, x0, #544
	add x15, x0, #576
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #672]
	str x13, [x0, #680]
	str x8, [x0, #688]
	str x9, [x0, #696]
	movz x7, #0, lsl #0
	ldr x8, [x0, #672]
	ldr x9, [x0, #680]
	ldr x10, [x0, #688]
	ldr x11, [x0, #696]
	ldr x2, [x0, #672]
	adds x8, x8, x2
	ldr x2, [x0, #680]
	adcs x9, x9, x2
	ldr x2, [x0, #688]
	adcs x10, x10, x2
	ldr x2, [x0, #696]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #672]
	str x9, [x0, #680]
	str x10, [x0, #688]
	str x11, [x0, #696]
	add x14, x0, #896
	add x15, x0, #896
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #608]
	str x13, [x0, #616]
	str x8, [x0, #624]
	str x9, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x2, [x0, #608]
	subs x8, x8, x2
	ldr x2, [x0, #616]
	sbcs x9, x9, x2
	ldr x2, [x0, #624]
	sbcs x10, x10, x2
	ldr x2, [x0, #632]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	add x14, x0, #896
	add x15, x0, #640
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #640]
	str x13, [x0, #648]
	str x8, [x0, #656]
	str x9, [x0, #664]
	add x14, x0, #832
	add x15, x0, #832
	bl {vg_p256_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #832]
	adds x8, x8, x2
	ldr x2, [x0, #840]
	adcs x9, x9, x2
	ldr x2, [x0, #848]
	adcs x10, x10, x2
	ldr x2, [x0, #856]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #640]
	ldr x9, [x0, #648]
	ldr x10, [x0, #656]
	ldr x11, [x0, #664]
	ldr x2, [x0, #832]
	subs x8, x8, x2
	ldr x2, [x0, #840]
	sbcs x9, x9, x2
	ldr x2, [x0, #848]
	sbcs x10, x10, x2
	ldr x2, [x0, #856]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	umov x30, v29.d[0]
25:
23:
	b 21f
20:
	ldr x1, [x0, #704]
	str x1, [x0, #608]
	ldr x1, [x0, #712]
	str x1, [x0, #616]
	ldr x1, [x0, #720]
	str x1, [x0, #624]
	ldr x1, [x0, #728]
	str x1, [x0, #632]
	ldr x1, [x0, #736]
	str x1, [x0, #640]
	ldr x1, [x0, #744]
	str x1, [x0, #648]
	ldr x1, [x0, #752]
	str x1, [x0, #656]
	ldr x1, [x0, #760]
	str x1, [x0, #664]
	ldr x1, [x0, #768]
	str x1, [x0, #672]
	ldr x1, [x0, #776]
	str x1, [x0, #680]
	ldr x1, [x0, #784]
	str x1, [x0, #688]
	ldr x1, [x0, #792]
	str x1, [x0, #696]
21:
	umov x30, v31.d[0]
	ret
	.p2align 6
