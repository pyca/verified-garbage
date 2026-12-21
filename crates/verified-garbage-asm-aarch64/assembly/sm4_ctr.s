// The functions of `src/sm4_ctr.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_ctr_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #224
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #128]
	str x20, [x5, #136]
	str x21, [x5, #144]
	str x22, [x5, #152]
	str x23, [x5, #160]
	str x24, [x5, #168]
	str x25, [x5, #176]
	str x26, [x5, #184]
	str x27, [x5, #192]
	str x28, [x5, #200]
	ldr x6, [x1, #0]
	rev x6, x6
	ldr x7, [x1, #8]
	rev x7, x7
	str x6, [x5, #208]
	str x7, [x5, #216]
	movz x10, #0, lsl #0
	adds x7, x7, x3
	adc x6, x6, x10
	rev x6, x6
	rev x7, x7
	str x7, [x1, #8]
	str x6, [x1, #0]
	add x23, x2, #0
	add x24, x3, #0
	cbz x24, 20f
21:
	ldr x6, [x5, #208]
	ldr x7, [x5, #216]
	movz x9, #1, lsl #0
	movz x10, #0, lsl #0
	rev x8, x6
	str x8, [x5, #0]
	rev x8, x7
	str x8, [x5, #8]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #16]
	rev x8, x7
	str x8, [x5, #24]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #32]
	rev x8, x7
	str x8, [x5, #40]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #48]
	rev x8, x7
	str x8, [x5, #56]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #64]
	rev x8, x7
	str x8, [x5, #72]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #80]
	rev x8, x7
	str x8, [x5, #88]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #96]
	rev x8, x7
	str x8, [x5, #104]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #112]
	rev x8, x7
	str x8, [x5, #120]
	adds x7, x7, x9
	adc x6, x6, x10
	str x6, [x5, #208]
	str x7, [x5, #216]
	ldr q16, [x0, #0]
	ldr q17, [x0, #16]
	ldr q18, [x0, #32]
	ldr q19, [x0, #48]
	ldr q20, [x0, #64]
	ldr q21, [x0, #80]
	ldr q22, [x0, #96]
	ldr q23, [x0, #112]
	ldr q0, [x5, #0]
	ldr q1, [x5, #16]
	ldr q2, [x5, #32]
	ldr q3, [x5, #48]
	ldr q4, [x5, #64]
	ldr q5, [x5, #80]
	ldr q6, [x5, #96]
	ldr q7, [x5, #112]
	rev32 v0.16b, v0.16b
	rev32 v1.16b, v1.16b
	rev32 v2.16b, v2.16b
	rev32 v3.16b, v3.16b
	rev32 v4.16b, v4.16b
	rev32 v5.16b, v5.16b
	rev32 v6.16b, v6.16b
	rev32 v7.16b, v7.16b
	sm4e v0.4s, v16.4s
	sm4e v1.4s, v16.4s
	sm4e v2.4s, v16.4s
	sm4e v3.4s, v16.4s
	sm4e v4.4s, v16.4s
	sm4e v5.4s, v16.4s
	sm4e v6.4s, v16.4s
	sm4e v7.4s, v16.4s
	sm4e v0.4s, v17.4s
	sm4e v1.4s, v17.4s
	sm4e v2.4s, v17.4s
	sm4e v3.4s, v17.4s
	sm4e v4.4s, v17.4s
	sm4e v5.4s, v17.4s
	sm4e v6.4s, v17.4s
	sm4e v7.4s, v17.4s
	sm4e v0.4s, v18.4s
	sm4e v1.4s, v18.4s
	sm4e v2.4s, v18.4s
	sm4e v3.4s, v18.4s
	sm4e v4.4s, v18.4s
	sm4e v5.4s, v18.4s
	sm4e v6.4s, v18.4s
	sm4e v7.4s, v18.4s
	sm4e v0.4s, v19.4s
	sm4e v1.4s, v19.4s
	sm4e v2.4s, v19.4s
	sm4e v3.4s, v19.4s
	sm4e v4.4s, v19.4s
	sm4e v5.4s, v19.4s
	sm4e v6.4s, v19.4s
	sm4e v7.4s, v19.4s
	sm4e v0.4s, v20.4s
	sm4e v1.4s, v20.4s
	sm4e v2.4s, v20.4s
	sm4e v3.4s, v20.4s
	sm4e v4.4s, v20.4s
	sm4e v5.4s, v20.4s
	sm4e v6.4s, v20.4s
	sm4e v7.4s, v20.4s
	sm4e v0.4s, v21.4s
	sm4e v1.4s, v21.4s
	sm4e v2.4s, v21.4s
	sm4e v3.4s, v21.4s
	sm4e v4.4s, v21.4s
	sm4e v5.4s, v21.4s
	sm4e v6.4s, v21.4s
	sm4e v7.4s, v21.4s
	sm4e v0.4s, v22.4s
	sm4e v1.4s, v22.4s
	sm4e v2.4s, v22.4s
	sm4e v3.4s, v22.4s
	sm4e v4.4s, v22.4s
	sm4e v5.4s, v22.4s
	sm4e v6.4s, v22.4s
	sm4e v7.4s, v22.4s
	sm4e v0.4s, v23.4s
	sm4e v1.4s, v23.4s
	sm4e v2.4s, v23.4s
	sm4e v3.4s, v23.4s
	sm4e v4.4s, v23.4s
	sm4e v5.4s, v23.4s
	sm4e v6.4s, v23.4s
	sm4e v7.4s, v23.4s
	rev64 v0.16b, v0.16b
	ext v0.16b, v0.16b, v0.16b, #8
	rev64 v1.16b, v1.16b
	ext v1.16b, v1.16b, v1.16b, #8
	rev64 v2.16b, v2.16b
	ext v2.16b, v2.16b, v2.16b, #8
	rev64 v3.16b, v3.16b
	ext v3.16b, v3.16b, v3.16b, #8
	rev64 v4.16b, v4.16b
	ext v4.16b, v4.16b, v4.16b, #8
	rev64 v5.16b, v5.16b
	ext v5.16b, v5.16b, v5.16b, #8
	rev64 v6.16b, v6.16b
	ext v6.16b, v6.16b, v6.16b, #8
	rev64 v7.16b, v7.16b
	ext v7.16b, v7.16b, v7.16b, #8
	str q0, [x5, #0]
	str q1, [x5, #16]
	str q2, [x5, #32]
	str q3, [x5, #48]
	str q4, [x5, #64]
	str q5, [x5, #80]
	str q6, [x5, #96]
	str q7, [x5, #112]
	lsr x13, x24, #3
	cbnz x13, 22f
	add x16, x24, #0
	b 23f
22:
	movz x16, #8, lsl #0
23:
	add x14, x5, #0
	add x14, x14, #0
	add x15, x23, #0
	add x17, x16, #0
24:
	ldr x8, [x14, #0]
	ldr x9, [x15, #0]
	eor x8, x8, x9
	str x8, [x15, #0]
	ldr x8, [x14, #8]
	ldr x9, [x15, #8]
	eor x8, x8, x9
	str x8, [x15, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 24b
	add x23, x15, #0
	sub x24, x24, x16
	cbnz x24, 21b
20:
	ldr x19, [x5, #128]
	ldr x20, [x5, #136]
	ldr x21, [x5, #144]
	ldr x22, [x5, #152]
	ldr x23, [x5, #160]
	ldr x24, [x5, #168]
	ldr x25, [x5, #176]
	ldr x26, [x5, #184]
	ldr x27, [x5, #192]
	ldr x28, [x5, #200]
	add sp, sp, #224
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #224
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	str q31, [x9, #192]
	str q31, [x9, #208]
	add sp, sp, #224
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_ctr:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #3264
	ldr xzr, [sp]
	add x4, sp, #0
	add x13, x3, #2
	lsr x13, x13, #3
	cbz x13, 20f
	add x5, x4, #0
	str x19, [x5, #3168]
	str x20, [x5, #3176]
	str x21, [x5, #3184]
	str x22, [x5, #3192]
	str x23, [x5, #3200]
	str x24, [x5, #3208]
	str x25, [x5, #3216]
	str x26, [x5, #3224]
	str x27, [x5, #3232]
	str x28, [x5, #3240]
	ldr x6, [x1, #0]
	rev x6, x6
	ldr x7, [x1, #8]
	rev x7, x7
	str x6, [x5, #3248]
	str x7, [x5, #3256]
	movz x10, #0, lsl #0
	adds x7, x7, x3
	adc x6, x6, x10
	rev x6, x6
	rev x7, x7
	str x7, [x1, #8]
	str x6, [x1, #0]
	add x23, x2, #0
	add x24, x3, #0
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	movz x1, #0, lsl #0
	add x2, x5, #0
	movz x3, #396, lsl #0
	bl {vg_sm4_prepare_keys}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	cbz x24, 22f
23:
	ldr x6, [x5, #3248]
	ldr x7, [x5, #3256]
	movz x9, #1, lsl #0
	movz x10, #0, lsl #0
	rev x8, x6
	str x8, [x5, #768]
	rev x8, x7
	str x8, [x5, #776]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #784]
	rev x8, x7
	str x8, [x5, #792]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #800]
	rev x8, x7
	str x8, [x5, #808]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #816]
	rev x8, x7
	str x8, [x5, #824]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #832]
	rev x8, x7
	str x8, [x5, #840]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #848]
	rev x8, x7
	str x8, [x5, #856]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #864]
	rev x8, x7
	str x8, [x5, #872]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #880]
	rev x8, x7
	str x8, [x5, #888]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #896]
	rev x8, x7
	str x8, [x5, #904]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #912]
	rev x8, x7
	str x8, [x5, #920]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #928]
	rev x8, x7
	str x8, [x5, #936]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #944]
	rev x8, x7
	str x8, [x5, #952]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #960]
	rev x8, x7
	str x8, [x5, #968]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #976]
	rev x8, x7
	str x8, [x5, #984]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #992]
	rev x8, x7
	str x8, [x5, #1000]
	adds x7, x7, x9
	adc x6, x6, x10
	rev x8, x6
	str x8, [x5, #1008]
	rev x8, x7
	str x8, [x5, #1016]
	adds x7, x7, x9
	adc x6, x6, x10
	str x6, [x5, #3248]
	str x7, [x5, #3256]
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	add x0, x5, #0
	movz x1, #396, lsl #0
	bl {vg_sm4_crypt_prepared}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	lsr x13, x24, #4
	cbnz x13, 24f
	add x16, x24, #0
	b 25f
24:
	movz x16, #16, lsl #0
25:
	add x14, x5, #0
	add x14, x14, #768
	add x15, x23, #0
	add x17, x16, #0
26:
	ldr x8, [x14, #0]
	ldr x9, [x15, #0]
	eor x8, x8, x9
	str x8, [x15, #0]
	ldr x8, [x14, #8]
	ldr x9, [x15, #8]
	eor x8, x8, x9
	str x8, [x15, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 26b
	add x23, x15, #0
	sub x24, x24, x16
	cbnz x24, 23b
22:
	ldr x19, [x5, #3168]
	ldr x20, [x5, #3176]
	ldr x21, [x5, #3184]
	ldr x22, [x5, #3192]
	ldr x23, [x5, #3200]
	ldr x24, [x5, #3208]
	ldr x25, [x5, #3216]
	ldr x26, [x5, #3224]
	ldr x27, [x5, #3232]
	ldr x28, [x5, #3240]
	b 21f
20:
	add x5, x4, #0
	str x19, [x5, #3168]
	str x20, [x5, #3176]
	str x21, [x5, #3184]
	str x22, [x5, #3192]
	str x23, [x5, #3200]
	str x24, [x5, #3208]
	str x25, [x5, #3216]
	str x26, [x5, #3224]
	str x27, [x5, #3232]
	str x28, [x5, #3240]
	ldr x6, [x1, #0]
	rev x6, x6
	ldr x7, [x1, #8]
	rev x7, x7
	str x6, [x5, #3248]
	str x7, [x5, #3256]
	movz x10, #0, lsl #0
	adds x7, x7, x3
	adc x6, x6, x10
	rev x6, x6
	rev x7, x7
	str x7, [x1, #8]
	str x6, [x1, #0]
	add x23, x2, #0
	add x24, x3, #0
	add x20, x30, #0
	bl {vg_sm4_serial_prepare}
	add x30, x20, #0
	cbz x24, 27f
28:
	ldr x6, [x5, #3248]
	ldr x7, [x5, #3256]
	movz x9, #1, lsl #0
	movz x10, #0, lsl #0
	rev x8, x6
	str x8, [x5, #768]
	rev x8, x7
	str x8, [x5, #776]
	adds x7, x7, x9
	adc x6, x6, x10
	str x6, [x5, #3248]
	str x7, [x5, #3256]
	add x14, x5, #256
	movz x21, #4, lsl #0
	add x20, x30, #0
	bl {vg_sm4_serial_crypt}
	add x30, x20, #0
	lsr x13, x24, #0
	cbnz x13, 29f
	add x16, x24, #0
	b 210f
29:
	movz x16, #1, lsl #0
210:
	add x14, x5, #0
	add x14, x14, #768
	add x15, x23, #0
	add x17, x16, #0
211:
	ldr x8, [x14, #0]
	ldr x9, [x15, #0]
	eor x8, x8, x9
	str x8, [x15, #0]
	ldr x8, [x14, #8]
	ldr x9, [x15, #8]
	eor x8, x8, x9
	str x8, [x15, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 211b
	add x23, x15, #0
	sub x24, x24, x16
	cbnz x24, 28b
27:
	ldr x19, [x5, #3168]
	ldr x20, [x5, #3176]
	ldr x21, [x5, #3184]
	ldr x22, [x5, #3192]
	ldr x23, [x5, #3200]
	ldr x24, [x5, #3208]
	ldr x25, [x5, #3216]
	ldr x26, [x5, #3224]
	ldr x27, [x5, #3232]
	ldr x28, [x5, #3240]
21:
	add sp, sp, #3264
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #3264
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #51, lsl #0
212:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 212b
	add sp, sp, #3264
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_ctr_final_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	add x4, sp, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x30, [x4, #48]
	str x25, [x4, #56]
	add x19, x0, #0
	add x21, x1, #0
	add x25, x4, #0
	lsr x9, x3, #4
	lsl x10, x9, #4
	add x22, x2, x10
	sub x23, x3, x10
	add x3, x9, #0
	bl {vg_sm4_ctr_sm4_core}
	cbz x23, 20f
	movz x9, #0, lsl #0
	str x9, [x25, #64]
	str x9, [x25, #72]
	add x0, x19, #0
	add x1, x21, #0
	add x2, x25, #64
	movz x3, #1, lsl #0
	bl {vg_sm4_ctr_sm4_core}
	add x9, x25, #64
21:
	ldrb w6, [x9, #0]
	ldrb w7, [x22, #0]
	eor x7, x7, x6
	strb w7, [x22, #0]
	add x9, x9, #1
	add x22, x22, #1
	sub x23, x23, #1
	cbnz x23, 21b
20:
	ldr x19, [x25, #0]
	ldr x20, [x25, #8]
	ldr x21, [x25, #16]
	ldr x22, [x25, #24]
	ldr x23, [x25, #32]
	ldr x24, [x25, #40]
	ldr x30, [x25, #48]
	ldr x25, [x25, #56]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	add sp, sp, #80
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #3360
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #52, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #3360
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_ctr_final:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	add x4, sp, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x30, [x4, #48]
	str x25, [x4, #56]
	add x19, x0, #0
	add x21, x1, #0
	add x25, x4, #0
	lsr x9, x3, #4
	lsl x10, x9, #4
	add x22, x2, x10
	sub x23, x3, x10
	add x3, x9, #0
	bl {vg_sm4_ctr_core}
	cbz x23, 20f
	movz x9, #0, lsl #0
	str x9, [x25, #64]
	str x9, [x25, #72]
	add x0, x19, #0
	add x1, x21, #0
	add x2, x25, #64
	movz x3, #1, lsl #0
	bl {vg_sm4_ctr_core}
	add x9, x25, #64
21:
	ldrb w6, [x9, #0]
	ldrb w7, [x22, #0]
	eor x7, x7, x6
	strb w7, [x22, #0]
	add x9, x9, #1
	add x22, x22, #1
	sub x23, x23, #1
	cbnz x23, 21b
20:
	ldr x19, [x25, #0]
	ldr x20, [x25, #8]
	ldr x21, [x25, #16]
	ldr x22, [x25, #24]
	ldr x23, [x25, #32]
	ldr x24, [x25, #40]
	ldr x30, [x25, #48]
	ldr x25, [x25, #56]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	add sp, sp, #80
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #3360
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #52, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #3360
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
