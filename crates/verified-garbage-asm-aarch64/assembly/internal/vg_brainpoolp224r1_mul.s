// The functions of `src/internal/vg_brainpoolp224r1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul:
	str x19, [x0, #1760]
	movz x19, #32, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1056]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1504]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1505]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1506]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1507]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1508]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1509]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1510]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1511]
	cbnz x19, 20b
	ldr x1, [x0, #512]
	str x1, [x0, #992]
	ldr x1, [x0, #520]
	str x1, [x0, #1000]
	ldr x1, [x0, #528]
	str x1, [x0, #1008]
	ldr x1, [x0, #536]
	str x1, [x0, #1016]
	ldr x1, [x0, #544]
	str x1, [x0, #1024]
	ldr x1, [x0, #552]
	str x1, [x0, #1032]
	ldr x1, [x0, #560]
	str x1, [x0, #1040]
	ldr x1, [x0, #568]
	str x1, [x0, #1048]
	ldr x1, [x0, #160]
	str x1, [x0, #512]
	ldr x1, [x0, #168]
	str x1, [x0, #520]
	ldr x1, [x0, #176]
	str x1, [x0, #528]
	ldr x1, [x0, #184]
	str x1, [x0, #536]
	ldr x1, [x0, #224]
	str x1, [x0, #544]
	ldr x1, [x0, #232]
	str x1, [x0, #552]
	ldr x1, [x0, #240]
	str x1, [x0, #560]
	ldr x1, [x0, #248]
	str x1, [x0, #568]
	ldr x1, [x0, #160]
	str x1, [x0, #576]
	ldr x1, [x0, #168]
	str x1, [x0, #584]
	ldr x1, [x0, #176]
	str x1, [x0, #592]
	ldr x1, [x0, #184]
	str x1, [x0, #600]
	movz x19, #256, lsl #0
21:
	sub x19, x19, #1
	mov v31.d[1], x30
	add x14, x0, #512
	add x15, x0, #512
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #544
	add x15, x0, #544
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	add x14, x0, #576
	add x15, x0, #576
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #544]
	adds x8, x8, x2
	ldr x2, [x0, #552]
	adcs x9, x9, x2
	ldr x2, [x0, #560]
	adcs x10, x10, x2
	ldr x2, [x0, #568]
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
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #544]
	adds x8, x8, x2
	ldr x2, [x0, #552]
	adcs x9, x9, x2
	ldr x2, [x0, #560]
	adcs x10, x10, x2
	ldr x2, [x0, #568]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	add x14, x0, #896
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #928]
	subs x8, x8, x2
	ldr x2, [x0, #936]
	sbcs x9, x9, x2
	ldr x2, [x0, #944]
	sbcs x10, x10, x2
	ldr x2, [x0, #952]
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
	ldr x2, [x0, #576]
	adds x8, x8, x2
	ldr x2, [x0, #584]
	adcs x9, x9, x2
	ldr x2, [x0, #592]
	adcs x10, x10, x2
	ldr x2, [x0, #600]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #576]
	adds x8, x8, x2
	ldr x2, [x0, #584]
	adcs x9, x9, x2
	ldr x2, [x0, #592]
	adcs x10, x10, x2
	ldr x2, [x0, #600]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	add x14, x0, #928
	add x15, x0, #960
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #928]
	str x13, [x0, #936]
	str x8, [x0, #944]
	str x9, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	movz x7, #0, lsl #0
	ldr x8, [x0, #928]
	ldr x9, [x0, #936]
	ldr x10, [x0, #944]
	ldr x11, [x0, #952]
	ldr x2, [x0, #960]
	subs x8, x8, x2
	ldr x2, [x0, #968]
	sbcs x9, x9, x2
	ldr x2, [x0, #976]
	sbcs x10, x10, x2
	ldr x2, [x0, #984]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #544]
	ldr x9, [x0, #552]
	ldr x10, [x0, #560]
	ldr x11, [x0, #568]
	ldr x2, [x0, #576]
	adds x8, x8, x2
	ldr x2, [x0, #584]
	adcs x9, x9, x2
	ldr x2, [x0, #592]
	adcs x10, x10, x2
	ldr x2, [x0, #600]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	movz x7, #0, lsl #0
	ldr x8, [x0, #544]
	ldr x9, [x0, #552]
	ldr x10, [x0, #560]
	ldr x11, [x0, #568]
	ldr x2, [x0, #576]
	adds x8, x8, x2
	ldr x2, [x0, #584]
	adcs x9, x9, x2
	ldr x2, [x0, #592]
	adcs x10, x10, x2
	ldr x2, [x0, #600]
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
	add x14, x0, #960
	add x15, x0, #608
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #960]
	str x13, [x0, #968]
	str x8, [x0, #976]
	str x9, [x0, #984]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #960]
	ldr x9, [x0, #968]
	ldr x10, [x0, #976]
	ldr x11, [x0, #984]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	add x14, x0, #256
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #672]
	str x13, [x0, #680]
	str x8, [x0, #688]
	str x9, [x0, #696]
	add x14, x0, #288
	add x15, x0, #864
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #608]
	str x13, [x0, #616]
	str x8, [x0, #624]
	str x9, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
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
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #672]
	subs x8, x8, x2
	ldr x2, [x0, #680]
	sbcs x9, x9, x2
	ldr x2, [x0, #688]
	sbcs x10, x10, x2
	ldr x2, [x0, #696]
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
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	add x14, x0, #608
	add x15, x0, #672
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #640]
	str x13, [x0, #648]
	str x8, [x0, #656]
	str x9, [x0, #664]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	add x14, x0, #256
	add x15, x0, #864
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	add x14, x0, #288
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #928]
	str x13, [x0, #936]
	str x8, [x0, #944]
	str x9, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	add x14, x0, #256
	add x15, x0, #864
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #928]
	ldr x9, [x0, #936]
	ldr x10, [x0, #944]
	ldr x11, [x0, #952]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	add x14, x0, #832
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	movz x7, #0, lsl #0
	ldr x8, [x0, #640]
	ldr x9, [x0, #648]
	ldr x10, [x0, #656]
	ldr x11, [x0, #664]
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	add x14, x0, #960
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #896
	add x15, x0, #608
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #608]
	str x13, [x0, #616]
	str x8, [x0, #624]
	str x9, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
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
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	add x14, x0, #896
	add x15, x0, #832
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #960
	add x15, x0, #672
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #672]
	str x13, [x0, #680]
	str x8, [x0, #688]
	str x9, [x0, #696]
	movz x7, #0, lsl #0
	ldr x8, [x0, #672]
	ldr x9, [x0, #680]
	ldr x10, [x0, #688]
	ldr x11, [x0, #696]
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
	str x8, [x0, #672]
	str x9, [x0, #680]
	str x10, [x0, #688]
	str x11, [x0, #696]
	umov x30, v31.d[1]
	mov v31.d[1], x30
	add x14, x0, #608
	add x15, x0, #992
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #640
	add x15, x0, #1024
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	add x14, x0, #672
	add x15, x0, #224
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #640]
	adds x8, x8, x2
	ldr x2, [x0, #648]
	adcs x9, x9, x2
	ldr x2, [x0, #656]
	adcs x10, x10, x2
	ldr x2, [x0, #664]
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
	ldr x8, [x0, #992]
	ldr x9, [x0, #1000]
	ldr x10, [x0, #1008]
	ldr x11, [x0, #1016]
	ldr x2, [x0, #1024]
	adds x8, x8, x2
	ldr x2, [x0, #1032]
	adcs x9, x9, x2
	ldr x2, [x0, #1040]
	adcs x10, x10, x2
	ldr x2, [x0, #1048]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	add x14, x0, #896
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #928]
	subs x8, x8, x2
	ldr x2, [x0, #936]
	sbcs x9, x9, x2
	ldr x2, [x0, #944]
	sbcs x10, x10, x2
	ldr x2, [x0, #952]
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
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #992]
	ldr x9, [x0, #1000]
	ldr x10, [x0, #1008]
	ldr x11, [x0, #1016]
	ldr x2, [x0, #224]
	adds x8, x8, x2
	ldr x2, [x0, #232]
	adcs x9, x9, x2
	ldr x2, [x0, #240]
	adcs x10, x10, x2
	ldr x2, [x0, #248]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	add x14, x0, #928
	add x15, x0, #960
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #928]
	str x13, [x0, #936]
	str x8, [x0, #944]
	str x9, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	movz x7, #0, lsl #0
	ldr x8, [x0, #928]
	ldr x9, [x0, #936]
	ldr x10, [x0, #944]
	ldr x11, [x0, #952]
	ldr x2, [x0, #960]
	subs x8, x8, x2
	ldr x2, [x0, #968]
	sbcs x9, x9, x2
	ldr x2, [x0, #976]
	sbcs x10, x10, x2
	ldr x2, [x0, #984]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #640]
	ldr x9, [x0, #648]
	ldr x10, [x0, #656]
	ldr x11, [x0, #664]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x2, [x0, #224]
	adds x8, x8, x2
	ldr x2, [x0, #232]
	adcs x9, x9, x2
	ldr x2, [x0, #240]
	adcs x10, x10, x2
	ldr x2, [x0, #248]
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
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	add x14, x0, #960
	add x15, x0, #704
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #960]
	str x13, [x0, #968]
	str x8, [x0, #976]
	str x9, [x0, #984]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #960]
	ldr x9, [x0, #968]
	ldr x10, [x0, #976]
	ldr x11, [x0, #984]
	ldr x2, [x0, #704]
	subs x8, x8, x2
	ldr x2, [x0, #712]
	sbcs x9, x9, x2
	ldr x2, [x0, #720]
	sbcs x10, x10, x2
	ldr x2, [x0, #728]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	add x14, x0, #256
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #768]
	str x13, [x0, #776]
	str x8, [x0, #784]
	str x9, [x0, #792]
	add x14, x0, #288
	add x15, x0, #864
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #704]
	str x13, [x0, #712]
	str x8, [x0, #720]
	str x9, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
	ldr x2, [x0, #768]
	adds x8, x8, x2
	ldr x2, [x0, #776]
	adcs x9, x9, x2
	ldr x2, [x0, #784]
	adcs x10, x10, x2
	ldr x2, [x0, #792]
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
	str x8, [x0, #768]
	str x9, [x0, #776]
	str x10, [x0, #784]
	str x11, [x0, #792]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #768]
	subs x8, x8, x2
	ldr x2, [x0, #776]
	sbcs x9, x9, x2
	ldr x2, [x0, #784]
	sbcs x10, x10, x2
	ldr x2, [x0, #792]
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
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #768]
	adds x8, x8, x2
	ldr x2, [x0, #776]
	adcs x9, x9, x2
	ldr x2, [x0, #784]
	adcs x10, x10, x2
	ldr x2, [x0, #792]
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
	str x8, [x0, #768]
	str x9, [x0, #776]
	str x10, [x0, #784]
	str x11, [x0, #792]
	add x14, x0, #704
	add x15, x0, #768
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #736]
	str x13, [x0, #744]
	str x8, [x0, #752]
	str x9, [x0, #760]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	add x14, x0, #256
	add x15, x0, #864
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	add x14, x0, #288
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #928]
	str x13, [x0, #936]
	str x8, [x0, #944]
	str x9, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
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
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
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
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	add x14, x0, #256
	add x15, x0, #864
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #928]
	ldr x9, [x0, #936]
	ldr x10, [x0, #944]
	ldr x11, [x0, #952]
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
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	add x14, x0, #832
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	movz x7, #0, lsl #0
	ldr x8, [x0, #736]
	ldr x9, [x0, #744]
	ldr x10, [x0, #752]
	ldr x11, [x0, #760]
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
	str x8, [x0, #736]
	str x9, [x0, #744]
	str x10, [x0, #752]
	str x11, [x0, #760]
	add x14, x0, #960
	add x15, x0, #928
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #896
	add x15, x0, #704
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #704]
	str x13, [x0, #712]
	str x8, [x0, #720]
	str x9, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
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
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	add x14, x0, #896
	add x15, x0, #832
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #960
	add x15, x0, #768
	bl {vg_brainpoolp224r1_mul4_mod_p}
	str x12, [x0, #768]
	str x13, [x0, #776]
	str x8, [x0, #784]
	str x9, [x0, #792]
	movz x7, #0, lsl #0
	ldr x8, [x0, #768]
	ldr x9, [x0, #776]
	ldr x10, [x0, #784]
	ldr x11, [x0, #792]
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
	str x8, [x0, #768]
	str x9, [x0, #776]
	str x10, [x0, #784]
	str x11, [x0, #792]
	umov x30, v31.d[1]
	movz x7, #0, lsl #0
	add x16, x0, x19
	ldrb w1, [x16, #1504]
	sub x3, x7, x1
	ldr x1, [x0, #608]
	ldr x2, [x0, #704]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #512]
	ldr x1, [x0, #616]
	ldr x2, [x0, #712]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #520]
	ldr x1, [x0, #624]
	ldr x2, [x0, #720]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #528]
	ldr x1, [x0, #632]
	ldr x2, [x0, #728]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #536]
	ldr x1, [x0, #640]
	ldr x2, [x0, #736]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #544]
	ldr x1, [x0, #648]
	ldr x2, [x0, #744]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #552]
	ldr x1, [x0, #656]
	ldr x2, [x0, #752]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #560]
	ldr x1, [x0, #664]
	ldr x2, [x0, #760]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #568]
	ldr x1, [x0, #672]
	ldr x2, [x0, #768]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #576]
	ldr x1, [x0, #680]
	ldr x2, [x0, #776]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #584]
	ldr x1, [x0, #688]
	ldr x2, [x0, #784]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #592]
	ldr x1, [x0, #696]
	ldr x2, [x0, #792]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #600]
	cbnz x19, 21b
	ldr x19, [x0, #1760]
	ret
	.p2align 6
