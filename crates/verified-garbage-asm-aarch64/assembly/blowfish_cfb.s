// The functions of `src/blowfish_cfb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_cfb64_encrypt:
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
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	umov x8, v8.d[0]
	umov x9, v9.d[0]
	umov x10, v10.d[0]
	umov x11, v11.d[0]
	umov x12, v12.d[0]
	umov x13, v13.d[0]
	umov x14, v14.d[0]
	umov x15, v15.d[0]
	add x27, x5, #0
	add x4, x5, #0
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	add x5, x0, #0
	movz x7, #4, lsl #0
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	dup v8.2d, x8
	dup v9.2d, x9
	dup v10.2d, x10
	dup v11.2d, x11
	dup v12.2d, x12
	dup v13.2d, x13
	dup v14.2d, x14
	dup v15.2d, x15
	add x5, x27, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #0]
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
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
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	add sp, sp, #224
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_blowfish_cfb64_decrypt:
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
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	umov x8, v8.d[0]
	umov x9, v9.d[0]
	umov x10, v10.d[0]
	umov x11, v11.d[0]
	umov x12, v12.d[0]
	umov x13, v13.d[0]
	umov x14, v14.d[0]
	umov x15, v15.d[0]
	add x27, x5, #0
	add x4, x5, #0
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	add x5, x0, #0
	movz x7, #4, lsl #0
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	dup v8.2d, x8
	dup v9.2d, x9
	dup v10.2d, x10
	dup v11.2d, x11
	dup v12.2d, x12
	dup v13.2d, x13
	dup v14.2d, x14
	dup v15.2d, x15
	add x5, x27, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x5, #0]
	ldr x7, [x23, #0]
	eor x6, x6, x7
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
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
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	add sp, sp, #224
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_blowfish_cfb64_encrypt_final:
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
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	umov x8, v8.d[0]
	umov x9, v9.d[0]
	umov x10, v10.d[0]
	umov x11, v11.d[0]
	umov x12, v12.d[0]
	umov x13, v13.d[0]
	umov x14, v14.d[0]
	umov x15, v15.d[0]
	add x27, x5, #0
	add x4, x5, #0
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	add x5, x0, #0
	movz x7, #4, lsl #0
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	dup v8.2d, x8
	dup v9.2d, x9
	dup v10.2d, x10
	dup v11.2d, x11
	dup v12.2d, x12
	dup v13.2d, x13
	dup v14.2d, x14
	dup v15.2d, x15
	add x5, x27, #0
	lsr x8, x24, #3
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #0]
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #8
	b 23f
22:
	add x9, x5, #0
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x23, #0]
	eor x7, x7, x6
	strb w7, [x23, #0]
	add x9, x9, #1
	add x23, x23, #1
	sub x24, x24, #1
	cbnz x24, 24b
23:
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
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
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	add sp, sp, #224
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_blowfish_cfb64_decrypt_final:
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
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	umov x8, v8.d[0]
	umov x9, v9.d[0]
	umov x10, v10.d[0]
	umov x11, v11.d[0]
	umov x12, v12.d[0]
	umov x13, v13.d[0]
	umov x14, v14.d[0]
	umov x15, v15.d[0]
	add x27, x5, #0
	add x4, x5, #0
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	add x5, x0, #0
	movz x7, #4, lsl #0
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	dup v8.2d, x8
	dup v9.2d, x9
	dup v10.2d, x10
	dup v11.2d, x11
	dup v12.2d, x12
	dup v13.2d, x13
	dup v14.2d, x14
	dup v15.2d, x15
	add x5, x27, #0
	lsr x8, x24, #3
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x5, #0]
	ldr x7, [x23, #0]
	eor x6, x6, x7
	str x6, [x5, #0]
	add x23, x23, #8
	sub x24, x24, #8
	b 23f
22:
	add x9, x5, #0
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x23, #0]
	eor x7, x7, x6
	strb w7, [x23, #0]
	add x9, x9, #1
	add x23, x23, #1
	sub x24, x24, #1
	cbnz x24, 24b
23:
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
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
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	add sp, sp, #224
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
