// The functions of `src/internal/vg_argon2_compress.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_compress:
	dup v17.2d, x19
	movz x19, #8, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #0]
	str q0, [x3, #1024]
	ldr q0, [x0, #16]
	ldr q1, [x1, #16]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #16]
	str q0, [x3, #1040]
	ldr q0, [x0, #32]
	ldr q1, [x1, #32]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #32]
	str q0, [x3, #1056]
	ldr q0, [x0, #48]
	ldr q1, [x1, #48]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #48]
	str q0, [x3, #1072]
	ldr q0, [x0, #64]
	ldr q1, [x1, #64]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #64]
	str q0, [x3, #1088]
	ldr q0, [x0, #80]
	ldr q1, [x1, #80]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #80]
	str q0, [x3, #1104]
	ldr q0, [x0, #96]
	ldr q1, [x1, #96]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #96]
	str q0, [x3, #1120]
	ldr q0, [x0, #112]
	ldr q1, [x1, #112]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x3, #112]
	str q0, [x3, #1136]
	add x0, x0, #128
	add x1, x1, #128
	add x3, x3, #128
	sub x19, x19, #1
	cbnz x19, 20b
	sub x3, x3, #1024
	dup v16.2d, x2
	movz x19, #8, lsl #0
21:
	ldr x0, [x3, #1024]
	ldr x1, [x3, #1032]
	ldr x2, [x3, #1040]
	ldr x4, [x3, #1048]
	ldr x5, [x3, #1056]
	ldr x6, [x3, #1064]
	ldr x7, [x3, #1072]
	ldr x8, [x3, #1080]
	ldr x9, [x3, #1088]
	ldr x10, [x3, #1096]
	ldr x11, [x3, #1104]
	ldr x12, [x3, #1112]
	ldr x13, [x3, #1120]
	ldr x14, [x3, #1128]
	ldr x15, [x3, #1136]
	ldr x16, [x3, #1144]
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umull x17, w1, w6
	add x1, x1, x6
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	umull x17, w4, w8
	add x4, x4, x8
	add x4, x4, x17
	add x4, x4, x17
	eor x13, x13, x0
	ror x13, x13, #32
	eor x14, x14, x1
	ror x14, x14, #32
	eor x15, x15, x2
	ror x15, x15, #32
	eor x16, x16, x4
	ror x16, x16, #32
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	umull x17, w10, w14
	add x10, x10, x14
	add x10, x10, x17
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umull x17, w12, w16
	add x12, x12, x16
	add x12, x12, x17
	add x12, x12, x17
	eor x5, x5, x9
	ror x5, x5, #24
	eor x6, x6, x10
	ror x6, x6, #24
	eor x7, x7, x11
	ror x7, x7, #24
	eor x8, x8, x12
	ror x8, x8, #24
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umull x17, w1, w6
	add x1, x1, x6
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	umull x17, w4, w8
	add x4, x4, x8
	add x4, x4, x17
	add x4, x4, x17
	eor x13, x13, x0
	ror x13, x13, #16
	eor x14, x14, x1
	ror x14, x14, #16
	eor x15, x15, x2
	ror x15, x15, #16
	eor x16, x16, x4
	ror x16, x16, #16
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	umull x17, w10, w14
	add x10, x10, x14
	add x10, x10, x17
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umull x17, w12, w16
	add x12, x12, x16
	add x12, x12, x17
	add x12, x12, x17
	eor x5, x5, x9
	ror x5, x5, #63
	eor x6, x6, x10
	ror x6, x6, #63
	eor x7, x7, x11
	ror x7, x7, #63
	eor x8, x8, x12
	ror x8, x8, #63
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	add x0, x0, x17
	umull x17, w1, w7
	add x1, x1, x7
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umull x17, w4, w5
	add x4, x4, x5
	add x4, x4, x17
	add x4, x4, x17
	eor x16, x16, x0
	ror x16, x16, #32
	eor x13, x13, x1
	ror x13, x13, #32
	eor x14, x14, x2
	ror x14, x14, #32
	eor x15, x15, x4
	ror x15, x15, #32
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	umull x17, w12, w13
	add x12, x12, x13
	add x12, x12, x17
	add x12, x12, x17
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	umull x17, w10, w15
	add x10, x10, x15
	add x10, x10, x17
	add x10, x10, x17
	eor x6, x6, x11
	ror x6, x6, #24
	eor x7, x7, x12
	ror x7, x7, #24
	eor x8, x8, x9
	ror x8, x8, #24
	eor x5, x5, x10
	ror x5, x5, #24
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	add x0, x0, x17
	umull x17, w1, w7
	add x1, x1, x7
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umull x17, w4, w5
	add x4, x4, x5
	add x4, x4, x17
	add x4, x4, x17
	eor x16, x16, x0
	ror x16, x16, #16
	eor x13, x13, x1
	ror x13, x13, #16
	eor x14, x14, x2
	ror x14, x14, #16
	eor x15, x15, x4
	ror x15, x15, #16
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	umull x17, w12, w13
	add x12, x12, x13
	add x12, x12, x17
	add x12, x12, x17
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	umull x17, w10, w15
	add x10, x10, x15
	add x10, x10, x17
	add x10, x10, x17
	eor x6, x6, x11
	ror x6, x6, #63
	eor x7, x7, x12
	ror x7, x7, #63
	eor x8, x8, x9
	ror x8, x8, #63
	eor x5, x5, x10
	ror x5, x5, #63
	str x0, [x3, #1024]
	str x1, [x3, #1032]
	str x2, [x3, #1040]
	str x4, [x3, #1048]
	str x5, [x3, #1056]
	str x6, [x3, #1064]
	str x7, [x3, #1072]
	str x8, [x3, #1080]
	str x9, [x3, #1088]
	str x10, [x3, #1096]
	str x11, [x3, #1104]
	str x12, [x3, #1112]
	str x13, [x3, #1120]
	str x14, [x3, #1128]
	str x15, [x3, #1136]
	str x16, [x3, #1144]
	add x3, x3, #128
	sub x19, x19, #1
	cbnz x19, 21b
	sub x3, x3, #1024
	movz x19, #8, lsl #0
22:
	ldr x0, [x3, #1024]
	ldr x1, [x3, #1032]
	ldr x2, [x3, #1152]
	ldr x4, [x3, #1160]
	ldr x5, [x3, #1280]
	ldr x6, [x3, #1288]
	ldr x7, [x3, #1408]
	ldr x8, [x3, #1416]
	ldr x9, [x3, #1536]
	ldr x10, [x3, #1544]
	ldr x11, [x3, #1664]
	ldr x12, [x3, #1672]
	ldr x13, [x3, #1792]
	ldr x14, [x3, #1800]
	ldr x15, [x3, #1920]
	ldr x16, [x3, #1928]
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umull x17, w1, w6
	add x1, x1, x6
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	umull x17, w4, w8
	add x4, x4, x8
	add x4, x4, x17
	add x4, x4, x17
	eor x13, x13, x0
	ror x13, x13, #32
	eor x14, x14, x1
	ror x14, x14, #32
	eor x15, x15, x2
	ror x15, x15, #32
	eor x16, x16, x4
	ror x16, x16, #32
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	umull x17, w10, w14
	add x10, x10, x14
	add x10, x10, x17
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umull x17, w12, w16
	add x12, x12, x16
	add x12, x12, x17
	add x12, x12, x17
	eor x5, x5, x9
	ror x5, x5, #24
	eor x6, x6, x10
	ror x6, x6, #24
	eor x7, x7, x11
	ror x7, x7, #24
	eor x8, x8, x12
	ror x8, x8, #24
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umull x17, w1, w6
	add x1, x1, x6
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	umull x17, w4, w8
	add x4, x4, x8
	add x4, x4, x17
	add x4, x4, x17
	eor x13, x13, x0
	ror x13, x13, #16
	eor x14, x14, x1
	ror x14, x14, #16
	eor x15, x15, x2
	ror x15, x15, #16
	eor x16, x16, x4
	ror x16, x16, #16
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	umull x17, w10, w14
	add x10, x10, x14
	add x10, x10, x17
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umull x17, w12, w16
	add x12, x12, x16
	add x12, x12, x17
	add x12, x12, x17
	eor x5, x5, x9
	ror x5, x5, #63
	eor x6, x6, x10
	ror x6, x6, #63
	eor x7, x7, x11
	ror x7, x7, #63
	eor x8, x8, x12
	ror x8, x8, #63
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	add x0, x0, x17
	umull x17, w1, w7
	add x1, x1, x7
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umull x17, w4, w5
	add x4, x4, x5
	add x4, x4, x17
	add x4, x4, x17
	eor x16, x16, x0
	ror x16, x16, #32
	eor x13, x13, x1
	ror x13, x13, #32
	eor x14, x14, x2
	ror x14, x14, #32
	eor x15, x15, x4
	ror x15, x15, #32
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	umull x17, w12, w13
	add x12, x12, x13
	add x12, x12, x17
	add x12, x12, x17
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	umull x17, w10, w15
	add x10, x10, x15
	add x10, x10, x17
	add x10, x10, x17
	eor x6, x6, x11
	ror x6, x6, #24
	eor x7, x7, x12
	ror x7, x7, #24
	eor x8, x8, x9
	ror x8, x8, #24
	eor x5, x5, x10
	ror x5, x5, #24
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	add x0, x0, x17
	umull x17, w1, w7
	add x1, x1, x7
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umull x17, w4, w5
	add x4, x4, x5
	add x4, x4, x17
	add x4, x4, x17
	eor x16, x16, x0
	ror x16, x16, #16
	eor x13, x13, x1
	ror x13, x13, #16
	eor x14, x14, x2
	ror x14, x14, #16
	eor x15, x15, x4
	ror x15, x15, #16
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	umull x17, w12, w13
	add x12, x12, x13
	add x12, x12, x17
	add x12, x12, x17
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	umull x17, w10, w15
	add x10, x10, x15
	add x10, x10, x17
	add x10, x10, x17
	eor x6, x6, x11
	ror x6, x6, #63
	eor x7, x7, x12
	ror x7, x7, #63
	eor x8, x8, x9
	ror x8, x8, #63
	eor x5, x5, x10
	ror x5, x5, #63
	str x0, [x3, #1024]
	str x1, [x3, #1032]
	str x2, [x3, #1152]
	str x4, [x3, #1160]
	str x5, [x3, #1280]
	str x6, [x3, #1288]
	str x7, [x3, #1408]
	str x8, [x3, #1416]
	str x9, [x3, #1536]
	str x10, [x3, #1544]
	str x11, [x3, #1664]
	str x12, [x3, #1672]
	str x13, [x3, #1792]
	str x14, [x3, #1800]
	str x15, [x3, #1920]
	str x16, [x3, #1928]
	add x3, x3, #16
	sub x19, x19, #1
	cbnz x19, 22b
	sub x3, x3, #128
	umov x2, v16.d[0]
	movz x19, #8, lsl #0
23:
	ldr q0, [x3, #1024]
	ldr q1, [x3, #0]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #0]
	ldr q0, [x3, #1040]
	ldr q1, [x3, #16]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #16]
	ldr q0, [x3, #1056]
	ldr q1, [x3, #32]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #32]
	ldr q0, [x3, #1072]
	ldr q1, [x3, #48]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #48]
	ldr q0, [x3, #1088]
	ldr q1, [x3, #64]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #64]
	ldr q0, [x3, #1104]
	ldr q1, [x3, #80]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #80]
	ldr q0, [x3, #1120]
	ldr q1, [x3, #96]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #96]
	ldr q0, [x3, #1136]
	ldr q1, [x3, #112]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #112]
	add x2, x2, #128
	add x3, x3, #128
	sub x19, x19, #1
	cbnz x19, 23b
	umov x19, v17.d[0]
	ret
	.p2align 6
