// The functions of `src/internal/vg_mldsa_rej_bounded_poly4_eta2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_poly4_eta2:
	add x12, x30, #0
	bl {vg_mldsa_rej_bounded_setup}
	add x30, x12, #0
	movz x20, #2, lsl #0
20:
	add x22, x19, #0
	add x23, x19, #400
	add x24, x19, #840
	add x25, x19, #1384
	add x26, x19, #1928
	add x27, x19, #2472
	movz x28, #2, lsl #0
21:
	add x1, x19, #1512
	add x1, x1, #1512
	str x30, [x1, #128]
	add x0, x22, #0
	ldr x16, [sp, #0]
	blr x16
	ldr x30, [x19, #3152]
	ldr x6, [x22, #0]
	ldr x7, [x22, #8]
	str x6, [x24, #0]
	str x7, [x25, #0]
	ldr x6, [x22, #16]
	ldr x7, [x22, #24]
	str x6, [x24, #8]
	str x7, [x25, #8]
	ldr x6, [x22, #32]
	ldr x7, [x22, #40]
	str x6, [x24, #16]
	str x7, [x25, #16]
	ldr x6, [x22, #48]
	ldr x7, [x22, #56]
	str x6, [x24, #24]
	str x7, [x25, #24]
	ldr x6, [x22, #64]
	ldr x7, [x22, #72]
	str x6, [x24, #32]
	str x7, [x25, #32]
	ldr x6, [x22, #80]
	ldr x7, [x22, #88]
	str x6, [x24, #40]
	str x7, [x25, #40]
	ldr x6, [x22, #96]
	ldr x7, [x22, #104]
	str x6, [x24, #48]
	str x7, [x25, #48]
	ldr x6, [x22, #112]
	ldr x7, [x22, #120]
	str x6, [x24, #56]
	str x7, [x25, #56]
	ldr x6, [x22, #128]
	ldr x7, [x22, #136]
	str x6, [x24, #64]
	str x7, [x25, #64]
	ldr x6, [x22, #144]
	ldr x7, [x22, #152]
	str x6, [x24, #72]
	str x7, [x25, #72]
	ldr x6, [x22, #160]
	ldr x7, [x22, #168]
	str x6, [x24, #80]
	str x7, [x25, #80]
	ldr x6, [x22, #176]
	ldr x7, [x22, #184]
	str x6, [x24, #88]
	str x7, [x25, #88]
	ldr x6, [x22, #192]
	ldr x7, [x22, #200]
	str x6, [x24, #96]
	str x7, [x25, #96]
	ldr x6, [x22, #208]
	ldr x7, [x22, #216]
	str x6, [x24, #104]
	str x7, [x25, #104]
	ldr x6, [x22, #224]
	ldr x7, [x22, #232]
	str x6, [x24, #112]
	str x7, [x25, #112]
	ldr x6, [x22, #240]
	ldr x7, [x22, #248]
	str x6, [x24, #120]
	str x7, [x25, #120]
	ldr x6, [x22, #256]
	ldr x7, [x22, #264]
	str x6, [x24, #128]
	str x7, [x25, #128]
	add x1, x19, #1512
	add x1, x1, #1512
	str x30, [x1, #128]
	add x0, x23, #0
	ldr x16, [sp, #0]
	blr x16
	ldr x30, [x19, #3152]
	ldr x6, [x23, #0]
	ldr x7, [x23, #8]
	str x6, [x26, #0]
	str x7, [x27, #0]
	ldr x6, [x23, #16]
	ldr x7, [x23, #24]
	str x6, [x26, #8]
	str x7, [x27, #8]
	ldr x6, [x23, #32]
	ldr x7, [x23, #40]
	str x6, [x26, #16]
	str x7, [x27, #16]
	ldr x6, [x23, #48]
	ldr x7, [x23, #56]
	str x6, [x26, #24]
	str x7, [x27, #24]
	ldr x6, [x23, #64]
	ldr x7, [x23, #72]
	str x6, [x26, #32]
	str x7, [x27, #32]
	ldr x6, [x23, #80]
	ldr x7, [x23, #88]
	str x6, [x26, #40]
	str x7, [x27, #40]
	ldr x6, [x23, #96]
	ldr x7, [x23, #104]
	str x6, [x26, #48]
	str x7, [x27, #48]
	ldr x6, [x23, #112]
	ldr x7, [x23, #120]
	str x6, [x26, #56]
	str x7, [x27, #56]
	ldr x6, [x23, #128]
	ldr x7, [x23, #136]
	str x6, [x26, #64]
	str x7, [x27, #64]
	ldr x6, [x23, #144]
	ldr x7, [x23, #152]
	str x6, [x26, #72]
	str x7, [x27, #72]
	ldr x6, [x23, #160]
	ldr x7, [x23, #168]
	str x6, [x26, #80]
	str x7, [x27, #80]
	ldr x6, [x23, #176]
	ldr x7, [x23, #184]
	str x6, [x26, #88]
	str x7, [x27, #88]
	ldr x6, [x23, #192]
	ldr x7, [x23, #200]
	str x6, [x26, #96]
	str x7, [x27, #96]
	ldr x6, [x23, #208]
	ldr x7, [x23, #216]
	str x6, [x26, #104]
	str x7, [x27, #104]
	ldr x6, [x23, #224]
	ldr x7, [x23, #232]
	str x6, [x26, #112]
	str x7, [x27, #112]
	ldr x6, [x23, #240]
	ldr x7, [x23, #248]
	str x6, [x26, #120]
	str x7, [x27, #120]
	ldr x6, [x23, #256]
	ldr x7, [x23, #264]
	str x6, [x26, #128]
	str x7, [x27, #128]
	add x24, x24, #136
	add x25, x25, #136
	add x26, x26, #136
	add x27, x27, #136
	sub x28, x28, #1
	cbnz x28, 21b
	add x24, x19, #840
	add x25, x21, #0
	add x26, x19, #3952
	add x26, x26, #3952
	movz x27, #4, lsl #0
22:
	add x2, x24, #0
	add x3, x25, #0
	ldr x4, [x26, #0]
	movz x6, #256, lsl #0
	sub x6, x6, x4
	lsl x6, x6, #2
	add x3, x3, x6
	movz x5, #272, lsl #0
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	movz x10, #2, lsl #0
	movz x11, #15, lsl #0
	movz x15, #15, lsl #0
	movz x6, #65280, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65281, lsl #32
	movk x6, #65535, lsl #48
	movz x7, #65282, lsl #0
	movk x7, #65535, lsl #16
	movk x7, #65283, lsl #32
	movk x7, #65535, lsl #48
	dup v25.2d, x6
	mov v25.d[1], x7
	dup v23.16b, w11
	dup v22.4s, w15
	dup v21.4s, w9
	dup v20.4s, w10
	add v20.4s, v20.4s, v21.4s
	movz x6, #13, lsl #0
	dup v18.4s, w6
	movz x6, #5, lsl #0
	dup v19.4s, w6
	movz x6, #1, lsl #0
	movk x6, #0, lsl #16
	movk x6, #2, lsl #32
	movk x6, #0, lsl #48
	movz x7, #4, lsl #0
	movk x7, #0, lsl #16
	movk x7, #8, lsl #32
	movk x7, #0, lsl #48
	dup v24.2d, x6
	mov v24.d[1], x7
	movz x0, #0, lsl #0
	movz x16, #4, lsl #0
	add x12, x19, #3000
	add x12, x12, #3000
	subs x8, x4, x16
	csel x8, x5, x0, hs
	cbz x8, 23f
24:
	ldr w6, [x2, #0]
	dup v0.4s, w6
	and v1.16b, v0.16b, v23.16b
	ushr v0.16b, v0.16b, #4
	zip1 v0.16b, v1.16b, v0.16b
	tbl v1.16b, {v0.16b}, v25.16b
	sub v2.4s, v1.4s, v22.4s
	ushr v2.4s, v2.4s, #31
	mul v2.4s, v2.4s, v24.4s
	umov x6, v2.d[0]
	umov x7, v2.d[1]
	add x6, x6, x7
	lsr x7, x6, #32
	add x6, x6, x7
	and x6, x6, x11
	lsl x6, x6, #6
	add x13, x12, x6
	ldr q6, [x13, #0]
	ldr x6, [x13, #32]
	mul v2.4s, v1.4s, v18.4s
	ushr v2.4s, v2.4s, #6
	mul v2.4s, v2.4s, v19.4s
	sub v1.4s, v1.4s, v2.4s
	sub v1.4s, v20.4s, v1.4s
	sub v2.4s, v1.4s, v21.4s
	umin v1.4s, v1.4s, v2.4s
	tbl v1.16b, {v1.16b}, v6.16b
	str q1, [x3, #0]
	lsl x7, x6, #2
	add x3, x3, x7
	sub x4, x4, x6
	add x2, x2, #2
	sub x5, x5, #2
	subs x8, x4, x16
	csel x8, x5, x0, hs
	cbnz x8, 24b
23:
	movz x16, #10, lsl #0
	movz x17, #5, lsl #0
	mul x8, x4, x5
	cbz x8, 25f
26:
	ldrb w6, [x2, #0]
	add x2, x2, #1
	sub x5, x5, #1
	and x7, x6, x11
	cbz x4, 27f
	sub x8, x7, x15
	lsr x12, x8, #63
	add x13, x7, #0
	sub x13, x13, x16
	lsr x14, x13, #63
	madd x13, x14, x16, x13
	sub x13, x13, x17
	lsr x14, x13, #63
	madd x13, x14, x17, x13
	sub x13, x10, x13
	lsr x14, x13, #63
	madd x13, x14, x9, x13
	str w13, [x3, #0]
	lsl x14, x12, #2
	add x3, x3, x14
	sub x4, x4, x12
	lsr x7, x6, #4
	cbz x4, 28f
	sub x8, x7, x15
	lsr x12, x8, #63
	add x13, x7, #0
	sub x13, x13, x16
	lsr x14, x13, #63
	madd x13, x14, x16, x13
	sub x13, x13, x17
	lsr x14, x13, #63
	madd x13, x14, x17, x13
	sub x13, x10, x13
	lsr x14, x13, #63
	madd x13, x14, x9, x13
	str w13, [x3, #0]
	lsl x14, x12, #2
	add x3, x3, x14
	sub x4, x4, x12
28:
27:
	mul x8, x4, x5
	cbnz x8, 26b
25:
	str x4, [x26, #0]
	add x24, x24, #544
	add x25, x25, #1024
	add x26, x26, #8
	sub x27, x27, #1
	cbnz x27, 22b
	ldr x27, [x19, #7904]
	ldr x6, [x19, #7912]
	orr x27, x27, x6
	ldr x6, [x19, #7920]
	orr x27, x27, x6
	ldr x6, [x19, #7928]
	orr x27, x27, x6
	sub x20, x20, #1
	mul x8, x20, x27
	cbnz x8, 20b
	add x12, x30, #0
	bl {vg_mldsa_rej_bounded_mask}
	add x30, x12, #0
	sub x27, x27, #1
	lsr x27, x27, #63
	add x0, x27, #0
	ldr x8, [x19, #8048]
	mov v8.d[0], x8
	ldr x8, [x19, #8056]
	mov v9.d[0], x8
	ldr x8, [x19, #8064]
	mov v10.d[0], x8
	ldr x8, [x19, #8072]
	mov v11.d[0], x8
	ldr x8, [x19, #8080]
	mov v12.d[0], x8
	ldr x8, [x19, #8088]
	mov v13.d[0], x8
	ldr x8, [x19, #8096]
	mov v14.d[0], x8
	ldr x8, [x19, #8104]
	mov v15.d[0], x8
	ldr x20, [x19, #7976]
	ldr x21, [x19, #7984]
	ldr x22, [x19, #7992]
	ldr x23, [x19, #8000]
	ldr x24, [x19, #8008]
	ldr x25, [x19, #8016]
	ldr x26, [x19, #8024]
	ldr x27, [x19, #8032]
	ldr x28, [x19, #8040]
	ldr x19, [x19, #7968]
	ret
	.p2align 6
