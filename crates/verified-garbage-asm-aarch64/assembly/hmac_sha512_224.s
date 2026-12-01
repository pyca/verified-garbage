// The functions of `src/hmac_sha512_224.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_sha512_224_init_sha512:
	movz x10, #128, lsl #0
	movz x12, #0, lsl #0
	subs x11, x10, x3
	csel x9, x12, x3, hs
	cbnz x9, 20f
	sub sp, sp, #752
	add x4, sp, #0
	str x19, [x4, #688]
	str x20, [x4, #696]
	str x21, [x4, #704]
	str x22, [x4, #712]
	str x24, [x4, #720]
	str x30, [x4, #728]
	str x23, [x4, #736]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x4, #0
	add x24, x3, #0
	add x0, x19, #0
	bl {vg_sha512_224_init}
	add x0, x21, #0
	bl {vg_sha512_224_init}
	bl {vg_hmac_keys_64_128}
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress_sha512}
	add x19, x21, #0
	add x1, x21, #64
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress_sha512}
	ldr x19, [x23, #688]
	ldr x20, [x23, #696]
	ldr x21, [x23, #704]
	ldr x22, [x23, #712]
	ldr x24, [x23, #720]
	ldr x30, [x23, #728]
	ldr x23, [x23, #736]
	add sp, sp, #752
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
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
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	add sp, sp, #768
21:
	ret
20:
	sub sp, sp, #3408
	add x4, sp, #0
	str x19, [x4, #1872]
	str x20, [x4, #1880]
	str x21, [x4, #1888]
	str x22, [x4, #1896]
	str x24, [x4, #1904]
	str x30, [x4, #1912]
	str x23, [x4, #1920]
	add x23, x4, #0
	add x19, x2, #0
	add x20, x3, #0
	add x21, x0, #0
	add x22, x1, #0
	lsr x9, x20, #7
	cbz x9, 23f
	sub x9, x20, #128
	cbz x9, 25f
	add x0, x23, #2528
	bl {vg_sha512_224_init}
	add x0, x23, #2528
	movz x1, #0, lsl #0
	add x2, x19, #0
	add x3, x20, #0
	add x4, x23, #0
	bl {vg_sha512_update_scratch_sha512}
	add x0, x23, #2528
	add x1, x20, #0
	add x2, x23, #2776
	add x3, x23, #0
	bl {vg_sha512_finalize_scratch_sha512}
	add x2, x23, #2776
	movz x3, #28, lsl #0
	b 26f
25:
	add x2, x19, #0
	add x3, x20, #0
26:
	b 24f
23:
	add x2, x19, #0
	add x3, x20, #0
24:
	add x0, x21, #0
	add x1, x22, #0
	add x4, x23, #0
	bl {vg_hmac_sha512_224_init_scratch_sha512}
	ldr x19, [x23, #1872]
	ldr x20, [x23, #1880]
	ldr x21, [x23, #1888]
	ldr x22, [x23, #1896]
	ldr x24, [x23, #1904]
	ldr x30, [x23, #1912]
	ldr x23, [x23, #1920]
	add sp, sp, #3408
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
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
	sub sp, sp, #3424
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #53, lsl #0
27:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 27b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #3424
	b 21b
	.p2align 6

vg_hmac_sha512_224_finalize_sha512:
	sub sp, sp, #816
	add x4, sp, #0
	str x19, [x4, #688]
	str x20, [x4, #696]
	str x21, [x4, #704]
	str x22, [x4, #712]
	str x24, [x4, #720]
	str x30, [x4, #728]
	str x23, [x4, #736]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x3, #0
	add x23, x4, #0
	add x1, x2, #0
	add x2, x23, #744
	add x3, x23, #0
	bl {vg_sha512_finalize_scratch_sha512}
	ldp x9, x10, [x20, #0]
	stp x9, x10, [x19, #0]
	ldp x9, x10, [x20, #16]
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x20, #32]
	stp x9, x10, [x19, #32]
	ldp x9, x10, [x20, #48]
	stp x9, x10, [x19, #48]
	ldr x9, [x23, #744]
	ldr x10, [x23, #752]
	stp x9, x10, [x19, #64]
	ldr x9, [x23, #760]
	str x9, [x19, #80]
	ldr w9, [x23, #768]
	str w9, [x19, #88]
	add x24, x21, #0
	add x21, x19, #64
	add x20, x23, #0
	movz x9, #128, lsl #0
	str w9, [x21, #28]
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	stp x10, x10, [x21, #32]
	stp x10, x10, [x21, #48]
	stp x10, x10, [x21, #64]
	stp x10, x10, [x21, #80]
	stp x10, x10, [x21, #96]
	movz x22, #156, lsl #0
	lsr x9, x22, #61
	rev x9, x9
	str x9, [x19, #176]
	add x9, x22, x22
	add x9, x9, x9
	add x9, x9, x9
	rev x9, x9
	str x9, [x19, #184]
	add x1, x21, #0
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress_sha512}
	ldr x9, [x19, #0]
	rev x9, x9
	str x9, [x21, #0]
	ldr x9, [x19, #8]
	rev x9, x9
	str x9, [x21, #8]
	ldr x9, [x19, #16]
	rev x9, x9
	str x9, [x21, #16]
	ldr x9, [x19, #24]
	rev x9, x9
	str x9, [x21, #24]
	ldr x9, [x19, #32]
	rev x9, x9
	str x9, [x21, #32]
	ldr x9, [x19, #40]
	rev x9, x9
	str x9, [x21, #40]
	ldr x9, [x19, #48]
	rev x9, x9
	str x9, [x21, #48]
	ldr x9, [x19, #56]
	rev x9, x9
	str x9, [x21, #56]
	ldp x9, x10, [x21, #0]
	stp x9, x10, [x24, #0]
	ldr x9, [x21, #16]
	str x9, [x24, #16]
	ldr w9, [x21, #24]
	str w9, [x24, #24]
	ldr x19, [x23, #688]
	ldr x20, [x23, #696]
	ldr x21, [x23, #704]
	ldr x22, [x23, #712]
	ldr x24, [x23, #720]
	ldr x30, [x23, #728]
	ldr x23, [x23, #736]
	add sp, sp, #816
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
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
	sub sp, sp, #832
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #13, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #832
	ret
	.p2align 6

vg_hmac_sha512_224_init:
	movz x10, #128, lsl #0
	movz x12, #0, lsl #0
	subs x11, x10, x3
	csel x9, x12, x3, hs
	cbnz x9, 20f
	sub sp, sp, #752
	add x4, sp, #0
	str x19, [x4, #688]
	str x20, [x4, #696]
	str x21, [x4, #704]
	str x22, [x4, #712]
	str x24, [x4, #720]
	str x30, [x4, #728]
	str x23, [x4, #736]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x4, #0
	add x24, x3, #0
	add x0, x19, #0
	bl {vg_sha512_224_init}
	add x0, x21, #0
	bl {vg_sha512_224_init}
	bl {vg_hmac_keys_64_128}
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress}
	add x19, x21, #0
	add x1, x21, #64
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress}
	ldr x19, [x23, #688]
	ldr x20, [x23, #696]
	ldr x21, [x23, #704]
	ldr x22, [x23, #712]
	ldr x24, [x23, #720]
	ldr x30, [x23, #728]
	ldr x23, [x23, #736]
	add sp, sp, #752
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
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	add sp, sp, #768
21:
	ret
20:
	sub sp, sp, #3408
	add x4, sp, #0
	str x19, [x4, #1872]
	str x20, [x4, #1880]
	str x21, [x4, #1888]
	str x22, [x4, #1896]
	str x24, [x4, #1904]
	str x30, [x4, #1912]
	str x23, [x4, #1920]
	add x23, x4, #0
	add x19, x2, #0
	add x20, x3, #0
	add x21, x0, #0
	add x22, x1, #0
	lsr x9, x20, #7
	cbz x9, 23f
	sub x9, x20, #128
	cbz x9, 25f
	add x0, x23, #2528
	bl {vg_sha512_224_init}
	add x0, x23, #2528
	movz x1, #0, lsl #0
	add x2, x19, #0
	add x3, x20, #0
	add x4, x23, #0
	bl {vg_sha512_update_scratch}
	add x0, x23, #2528
	add x1, x20, #0
	add x2, x23, #2776
	add x3, x23, #0
	bl {vg_sha512_finalize_scratch}
	add x2, x23, #2776
	movz x3, #28, lsl #0
	b 26f
25:
	add x2, x19, #0
	add x3, x20, #0
26:
	b 24f
23:
	add x2, x19, #0
	add x3, x20, #0
24:
	add x0, x21, #0
	add x1, x22, #0
	add x4, x23, #0
	bl {vg_hmac_sha512_224_init_scratch}
	ldr x19, [x23, #1872]
	ldr x20, [x23, #1880]
	ldr x21, [x23, #1888]
	ldr x22, [x23, #1896]
	ldr x24, [x23, #1904]
	ldr x30, [x23, #1912]
	ldr x23, [x23, #1920]
	add sp, sp, #3408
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
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #3424
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #53, lsl #0
27:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 27b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #3424
	b 21b
	.p2align 6

vg_hmac_sha512_224_finalize:
	sub sp, sp, #816
	add x4, sp, #0
	str x19, [x4, #688]
	str x20, [x4, #696]
	str x21, [x4, #704]
	str x22, [x4, #712]
	str x24, [x4, #720]
	str x30, [x4, #728]
	str x23, [x4, #736]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x3, #0
	add x23, x4, #0
	add x1, x2, #0
	add x2, x23, #744
	add x3, x23, #0
	bl {vg_sha512_finalize_scratch}
	ldp x9, x10, [x20, #0]
	stp x9, x10, [x19, #0]
	ldp x9, x10, [x20, #16]
	stp x9, x10, [x19, #16]
	ldp x9, x10, [x20, #32]
	stp x9, x10, [x19, #32]
	ldp x9, x10, [x20, #48]
	stp x9, x10, [x19, #48]
	ldr x9, [x23, #744]
	ldr x10, [x23, #752]
	stp x9, x10, [x19, #64]
	ldr x9, [x23, #760]
	str x9, [x19, #80]
	ldr w9, [x23, #768]
	str w9, [x19, #88]
	add x24, x21, #0
	add x21, x19, #64
	add x20, x23, #0
	movz x9, #128, lsl #0
	str w9, [x21, #28]
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	stp x10, x10, [x21, #32]
	stp x10, x10, [x21, #48]
	stp x10, x10, [x21, #64]
	stp x10, x10, [x21, #80]
	stp x10, x10, [x21, #96]
	movz x22, #156, lsl #0
	lsr x9, x22, #61
	rev x9, x9
	str x9, [x19, #176]
	add x9, x22, x22
	add x9, x9, x9
	add x9, x9, x9
	rev x9, x9
	str x9, [x19, #184]
	add x1, x21, #0
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress}
	ldr x9, [x19, #0]
	rev x9, x9
	str x9, [x21, #0]
	ldr x9, [x19, #8]
	rev x9, x9
	str x9, [x21, #8]
	ldr x9, [x19, #16]
	rev x9, x9
	str x9, [x21, #16]
	ldr x9, [x19, #24]
	rev x9, x9
	str x9, [x21, #24]
	ldr x9, [x19, #32]
	rev x9, x9
	str x9, [x21, #32]
	ldr x9, [x19, #40]
	rev x9, x9
	str x9, [x21, #40]
	ldr x9, [x19, #48]
	rev x9, x9
	str x9, [x21, #48]
	ldr x9, [x19, #56]
	rev x9, x9
	str x9, [x21, #56]
	ldp x9, x10, [x21, #0]
	stp x9, x10, [x24, #0]
	ldr x9, [x21, #16]
	str x9, [x24, #16]
	ldr w9, [x21, #24]
	str w9, [x24, #24]
	ldr x19, [x23, #688]
	ldr x20, [x23, #696]
	ldr x21, [x23, #704]
	ldr x22, [x23, #712]
	ldr x24, [x23, #720]
	ldr x30, [x23, #728]
	ldr x23, [x23, #736]
	add sp, sp, #816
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
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #832
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #13, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #832
	ret
	.p2align 6
