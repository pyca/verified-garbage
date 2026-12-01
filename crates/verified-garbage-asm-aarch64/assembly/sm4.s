// The functions of `src/sm4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key_sm4:
	ldr q0, [x0, #0]
	rev32 v0.16b, v0.16b
	adrp x9, {VG_SM4_FK_CK}
	add x9, x9, {VG_SM4_FK_CK}
	ldr q1, [x9, #0]
	eor v0.16b, v0.16b, v1.16b
	ldr q1, [x9, #16]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #0]
	ldr q1, [x9, #32]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #16]
	ldr q1, [x9, #48]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #32]
	ldr q1, [x9, #64]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #48]
	ldr q1, [x9, #80]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #64]
	ldr q1, [x9, #96]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #80]
	ldr q1, [x9, #112]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #96]
	ldr q1, [x9, #128]
	sm4ekey v0.4s, v0.4s, v1.4s
	str q0, [x1, #112]
	movz x9, #0, lsl #0
	movi v0.2d, #0
	ret
	.p2align 6

vg_sm4_expand_key:
	add x13, x30, #0
	bl {vg_sm4_expand_key_core}
	add x30, x13, #0
	movz x1, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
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
	ret
	.p2align 6

vg_sm4_ecb_encrypt_sm4:
	ldr q16, [x0, #0]
	ldr q17, [x0, #16]
	ldr q18, [x0, #32]
	ldr q19, [x0, #48]
	ldr q20, [x0, #64]
	ldr q21, [x0, #80]
	ldr q22, [x0, #96]
	ldr q23, [x0, #112]
	lsr x13, x2, #3
	cbz x13, 20f
21:
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q2, [x1, #32]
	ldr q3, [x1, #48]
	ldr q4, [x1, #64]
	ldr q5, [x1, #80]
	ldr q6, [x1, #96]
	ldr q7, [x1, #112]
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
	str q0, [x1, #0]
	str q1, [x1, #16]
	str q2, [x1, #32]
	str q3, [x1, #48]
	str q4, [x1, #64]
	str q5, [x1, #80]
	str q6, [x1, #96]
	str q7, [x1, #112]
	add x1, x1, #128
	sub x2, x2, #8
	lsr x13, x2, #3
	cbnz x13, 21b
20:
	cbz x2, 22f
23:
	ldr q0, [x1, #0]
	rev32 v0.16b, v0.16b
	sm4e v0.4s, v16.4s
	sm4e v0.4s, v17.4s
	sm4e v0.4s, v18.4s
	sm4e v0.4s, v19.4s
	sm4e v0.4s, v20.4s
	sm4e v0.4s, v21.4s
	sm4e v0.4s, v22.4s
	sm4e v0.4s, v23.4s
	rev64 v0.16b, v0.16b
	ext v0.16b, v0.16b, v0.16b, #8
	str q0, [x1, #0]
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 23b
22:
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
	ret
	.p2align 6

vg_sm4_ecb_decrypt_sm4:
	ldr q16, [x0, #112]
	rev64 v16.4s, v16.4s
	ext v16.16b, v16.16b, v16.16b, #8
	ldr q17, [x0, #96]
	rev64 v17.4s, v17.4s
	ext v17.16b, v17.16b, v17.16b, #8
	ldr q18, [x0, #80]
	rev64 v18.4s, v18.4s
	ext v18.16b, v18.16b, v18.16b, #8
	ldr q19, [x0, #64]
	rev64 v19.4s, v19.4s
	ext v19.16b, v19.16b, v19.16b, #8
	ldr q20, [x0, #48]
	rev64 v20.4s, v20.4s
	ext v20.16b, v20.16b, v20.16b, #8
	ldr q21, [x0, #32]
	rev64 v21.4s, v21.4s
	ext v21.16b, v21.16b, v21.16b, #8
	ldr q22, [x0, #16]
	rev64 v22.4s, v22.4s
	ext v22.16b, v22.16b, v22.16b, #8
	ldr q23, [x0, #0]
	rev64 v23.4s, v23.4s
	ext v23.16b, v23.16b, v23.16b, #8
	lsr x13, x2, #3
	cbz x13, 20f
21:
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q2, [x1, #32]
	ldr q3, [x1, #48]
	ldr q4, [x1, #64]
	ldr q5, [x1, #80]
	ldr q6, [x1, #96]
	ldr q7, [x1, #112]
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
	str q0, [x1, #0]
	str q1, [x1, #16]
	str q2, [x1, #32]
	str q3, [x1, #48]
	str q4, [x1, #64]
	str q5, [x1, #80]
	str q6, [x1, #96]
	str q7, [x1, #112]
	add x1, x1, #128
	sub x2, x2, #8
	lsr x13, x2, #3
	cbnz x13, 21b
20:
	cbz x2, 22f
23:
	ldr q0, [x1, #0]
	rev32 v0.16b, v0.16b
	sm4e v0.4s, v16.4s
	sm4e v0.4s, v17.4s
	sm4e v0.4s, v18.4s
	sm4e v0.4s, v19.4s
	sm4e v0.4s, v20.4s
	sm4e v0.4s, v21.4s
	sm4e v0.4s, v22.4s
	sm4e v0.4s, v23.4s
	rev64 v0.16b, v0.16b
	ext v0.16b, v0.16b, v0.16b, #8
	str q0, [x1, #0]
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 23b
22:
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
	ret
	.p2align 6

vg_sm4_ecb_encrypt:
	sub sp, sp, #3264
	add x3, sp, #0
	add x13, x2, #1
	lsr x13, x13, #3
	cbz x13, 20f
	add x5, x3, #0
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
	add x23, x1, #0
	add x24, x2, #0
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
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 26b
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
	cbnz x13, 27f
	add x16, x24, #0
	b 28f
27:
	movz x16, #16, lsl #0
28:
	add x15, x5, #0
	add x15, x15, #768
	add x14, x23, #0
	add x17, x16, #0
29:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 29b
	add x23, x14, #0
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
	add x5, x3, #0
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
	add x23, x1, #0
	add x24, x2, #0
	add x20, x30, #0
	bl {vg_sm4_serial_prepare}
	add x30, x20, #0
	cbz x24, 210f
211:
	lsr x13, x24, #0
	cbnz x13, 212f
	add x16, x24, #0
	b 213f
212:
	movz x16, #1, lsl #0
213:
	add x14, x5, #0
	add x14, x14, #768
	add x15, x23, #0
	add x17, x16, #0
214:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 214b
	add x14, x5, #256
	movz x21, #4, lsl #0
	add x20, x30, #0
	bl {vg_sm4_serial_crypt}
	add x30, x20, #0
	lsr x13, x24, #0
	cbnz x13, 215f
	add x16, x24, #0
	b 216f
215:
	movz x16, #1, lsl #0
216:
	add x15, x5, #0
	add x15, x15, #768
	add x14, x23, #0
	add x17, x16, #0
217:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 217b
	add x23, x14, #0
	sub x24, x24, x16
	cbnz x24, 211b
210:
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1536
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2048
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2560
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #3072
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
	add sp, sp, #3264
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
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
	ret
	.p2align 6

vg_sm4_ecb_decrypt:
	sub sp, sp, #3264
	add x3, sp, #0
	add x13, x2, #1
	lsr x13, x13, #3
	cbz x13, 20f
	add x5, x3, #0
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
	add x23, x1, #0
	add x24, x2, #0
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	movz x1, #1, lsl #0
	add x2, x5, #0
	movz x3, #396, lsl #0
	bl {vg_sm4_prepare_keys}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	cbz x24, 22f
23:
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
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 26b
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
	cbnz x13, 27f
	add x16, x24, #0
	b 28f
27:
	movz x16, #16, lsl #0
28:
	add x15, x5, #0
	add x15, x15, #768
	add x14, x23, #0
	add x17, x16, #0
29:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 29b
	add x23, x14, #0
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
	add x5, x3, #0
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
	add x23, x1, #0
	add x24, x2, #0
	add x20, x30, #0
	bl {vg_sm4_serial_prepare}
	add x30, x20, #0
	cbz x24, 210f
211:
	lsr x13, x24, #0
	cbnz x13, 212f
	add x16, x24, #0
	b 213f
212:
	movz x16, #1, lsl #0
213:
	add x14, x5, #0
	add x14, x14, #768
	add x15, x23, #0
	add x17, x16, #0
214:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 214b
	add x14, x5, #380
	movz x21, #0, lsl #0
	sub x21, x21, #4
	add x20, x30, #0
	bl {vg_sm4_serial_crypt}
	add x30, x20, #0
	lsr x13, x24, #0
	cbnz x13, 215f
	add x16, x24, #0
	b 216f
215:
	movz x16, #1, lsl #0
216:
	add x15, x5, #0
	add x15, x15, #768
	add x14, x23, #0
	add x17, x16, #0
217:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 217b
	add x23, x14, #0
	sub x24, x24, x16
	cbnz x24, 211b
210:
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1536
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2048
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #2560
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
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #3072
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
	add sp, sp, #3264
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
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
	ret
	.p2align 6
