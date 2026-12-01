// The functions of `src/internal/vg_p256_verify_cached_digit.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_verify_cached_digit:
	mov v31.d[0], x30
	add x16, x0, x19
	ldrb w2, [x16, #1824]
	cbnz x2, 20f
	b 21f
20:
	lsr x3, x2, #7
	lsl x4, x3, #8
	sub x2, x2, x4
	movz x4, #0, lsl #0
	sub x3, x4, x3
	eor x2, x2, x3
	sub x2, x2, x3
	add x2, x2, #1
	lsr x2, x2, #1
	sub x17, x2, #1
	lsl x17, x17, #6
	movz x16, #6000, lsl #0
	add x16, x0, x16
	add x16, x16, x17
	ldr x4, [x16, #0]
	str x4, [x0, #5400]
	ldr x4, [x16, #8]
	str x4, [x0, #5408]
	ldr x4, [x16, #16]
	str x4, [x0, #5416]
	ldr x4, [x16, #24]
	str x4, [x0, #5424]
	ldr x4, [x16, #32]
	str x4, [x0, #5432]
	ldr x4, [x16, #40]
	str x4, [x0, #5440]
	ldr x4, [x16, #48]
	str x4, [x0, #5448]
	ldr x4, [x16, #56]
	str x4, [x0, #5456]
	sub x2, x2, #1
	movz x17, #96, lsl #0
	mul x2, x2, x17
	add x16, x0, #2848
	add x16, x16, x2
	ldr x4, [x16, #0]
	str x4, [x0, #704]
	ldr x4, [x16, #8]
	str x4, [x0, #712]
	ldr x4, [x16, #16]
	str x4, [x0, #720]
	ldr x4, [x16, #24]
	str x4, [x0, #728]
	ldr x4, [x16, #32]
	str x4, [x0, #736]
	ldr x4, [x16, #40]
	str x4, [x0, #744]
	ldr x4, [x16, #48]
	str x4, [x0, #752]
	ldr x4, [x16, #56]
	str x4, [x0, #760]
	ldr x4, [x16, #64]
	str x4, [x0, #768]
	ldr x4, [x16, #72]
	str x4, [x0, #776]
	ldr x4, [x16, #80]
	str x4, [x0, #784]
	ldr x4, [x16, #88]
	str x4, [x0, #792]
	add x16, x0, x19
	ldrb w3, [x16, #1824]
	lsr x3, x3, #7
	cbnz x3, 22f
	b 23f
22:
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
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
	str x8, [x0, #736]
	str x9, [x0, #744]
	str x10, [x0, #752]
	str x11, [x0, #760]
23:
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
	cbnz x2, 24f
	movz x7, #0, lsl #0
	ldr x1, [x0, #768]
	ldr x2, [x0, #776]
	orr x1, x1, x2
	ldr x2, [x0, #784]
	orr x1, x1, x2
	ldr x2, [x0, #792]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 26f
	bl {vg_p256_cached_add_head}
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
	cbnz x2, 28f
	bl {vg_p256_cached_add_tail}
	b 29f
28:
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
	cbnz x2, 210f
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
	b 211f
210:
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
211:
29:
	b 27f
26:
	ldr x1, [x0, #512]
	str x1, [x0, #608]
	ldr x1, [x0, #520]
	str x1, [x0, #616]
	ldr x1, [x0, #528]
	str x1, [x0, #624]
	ldr x1, [x0, #536]
	str x1, [x0, #632]
	ldr x1, [x0, #544]
	str x1, [x0, #640]
	ldr x1, [x0, #552]
	str x1, [x0, #648]
	ldr x1, [x0, #560]
	str x1, [x0, #656]
	ldr x1, [x0, #568]
	str x1, [x0, #664]
	ldr x1, [x0, #576]
	str x1, [x0, #672]
	ldr x1, [x0, #584]
	str x1, [x0, #680]
	ldr x1, [x0, #592]
	str x1, [x0, #688]
	ldr x1, [x0, #600]
	str x1, [x0, #696]
27:
	b 25f
24:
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
25:
	ldr x1, [x0, #608]
	str x1, [x0, #512]
	ldr x1, [x0, #616]
	str x1, [x0, #520]
	ldr x1, [x0, #624]
	str x1, [x0, #528]
	ldr x1, [x0, #632]
	str x1, [x0, #536]
	ldr x1, [x0, #640]
	str x1, [x0, #544]
	ldr x1, [x0, #648]
	str x1, [x0, #552]
	ldr x1, [x0, #656]
	str x1, [x0, #560]
	ldr x1, [x0, #664]
	str x1, [x0, #568]
	ldr x1, [x0, #672]
	str x1, [x0, #576]
	ldr x1, [x0, #680]
	str x1, [x0, #584]
	ldr x1, [x0, #688]
	str x1, [x0, #592]
	ldr x1, [x0, #696]
	str x1, [x0, #600]
21:
	umov x30, v31.d[0]
	ret
	.p2align 6
