// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub x14, x2, #64
	cbnz x14, 20f
	adrp x13, {VG_SLHDSA_SHA2_F}
	add x13, x13, {VG_SLHDSA_SHA2_F}
	ldr q24, [x13, #0]
	ldr q25, [x13, #16]
	ldr q26, [x13, #32]
	ldr q28, [x4, #3072]
	ldr q29, [x4, #3088]
	add x10, x0, #0
	add x11, x4, #512
	movz x12, #4, lsl #0
22:
	mov v19.16b, v25.16b
	ldr q16, [x10, #16]
	ldr q17, [x10, #32]
	ldr q18, [x10, #48]
	tbl v16.16b, {v16.16b, v17.16b}, v24.16b
	ext v17.16b, v17.16b, v18.16b, #10
	ext v18.16b, v18.16b, v19.16b, #10
	ext v19.16b, v19.16b, v26.16b, #10
	rev32 v19.16b, v19.16b
	mov v0.16b, v28.16b
	mov v1.16b, v29.16b
	rev32 v16.16b, v16.16b
	rev32 v17.16b, v17.16b
	rev32 v18.16b, v18.16b
	str q16, [x11, #0]
	str q17, [x11, #16]
	str q18, [x11, #32]
	str q19, [x11, #48]
	add x11, x11, #64
	add x10, x10, x1
	sub x12, x12, #1
	cbnz x12, 22b
	add x10, x4, #512
	add x11, x4, #0
	movz x12, #4, lsl #0
23:
	ldr q16, [x10, #0]
	ldr q17, [x10, #64]
	ldr q18, [x10, #128]
	ldr q19, [x10, #192]
	zip1 v20.4s, v16.4s, v17.4s
	zip2 v21.4s, v16.4s, v17.4s
	zip1 v22.4s, v18.4s, v19.4s
	zip2 v23.4s, v18.4s, v19.4s
	zip1 v16.2d, v20.2d, v22.2d
	zip2 v17.2d, v20.2d, v22.2d
	zip1 v18.2d, v21.2d, v23.2d
	zip2 v19.2d, v21.2d, v23.2d
	str q16, [x11, #0]
	str q17, [x11, #16]
	str q18, [x11, #32]
	str q19, [x11, #48]
	str q16, [x11, #256]
	str q17, [x11, #272]
	str q18, [x11, #288]
	str q19, [x11, #304]
	add x10, x10, #16
	add x11, x11, #64
	sub x12, x12, #1
	cbnz x12, 23b
	adrp x9, {VG_SHA256_K}
	add x9, x9, {VG_SHA256_K}
	ldr q16, [x9, #0]
	str q16, [x4, #512]
	ldr q16, [x9, #16]
	str q16, [x4, #528]
	ldr q16, [x9, #32]
	str q16, [x4, #544]
	ldr q16, [x9, #48]
	str q16, [x4, #560]
	ldr q16, [x9, #64]
	str q16, [x4, #576]
	ldr q16, [x9, #80]
	str q16, [x4, #592]
	ldr q16, [x9, #96]
	str q16, [x4, #608]
	ldr q16, [x9, #112]
	str q16, [x4, #624]
	ldr q16, [x9, #128]
	str q16, [x4, #640]
	ldr q16, [x9, #144]
	str q16, [x4, #656]
	ldr q16, [x9, #160]
	str q16, [x4, #672]
	ldr q16, [x9, #176]
	str q16, [x4, #688]
	ldr q16, [x9, #192]
	str q16, [x4, #704]
	ldr q16, [x9, #208]
	str q16, [x4, #720]
	ldr q16, [x9, #224]
	str q16, [x4, #736]
	ldr q16, [x9, #240]
	str q16, [x4, #752]
	dup v0.4s, v28.s[0]
	dup v1.4s, v28.s[1]
	dup v2.4s, v28.s[2]
	dup v3.4s, v28.s[3]
	dup v4.4s, v29.s[0]
	dup v5.4s, v29.s[1]
	dup v6.4s, v29.s[2]
	dup v7.4s, v29.s[3]
	add x12, x4, #512
	movz x10, #4, lsl #0
24:
	add x11, x4, #0
	movz x13, #16, lsl #0
25:
	ldr q16, [x11, #0]
	ldr q17, [x11, #16]
	ldr q18, [x11, #144]
	ldr q19, [x11, #224]
	ldr w14, [x12, #0]
	dup v20.4s, w14
	add v20.4s, v20.4s, v16.4s
	add v7.4s, v7.4s, v20.4s
	shl v23.4s, v17.4s, #25
	sri v23.4s, v17.4s, #7
	shl v21.4s, v17.4s, #14
	sri v21.4s, v17.4s, #18
	eor v23.16b, v23.16b, v21.16b
	ushr v22.4s, v17.4s, #3
	eor v23.16b, v23.16b, v22.16b
	shl v24.4s, v19.4s, #15
	sri v24.4s, v19.4s, #17
	shl v21.4s, v19.4s, #13
	sri v21.4s, v19.4s, #19
	eor v24.16b, v24.16b, v21.16b
	ushr v22.4s, v19.4s, #10
	eor v24.16b, v24.16b, v22.16b
	add v16.4s, v16.4s, v18.4s
	add v23.4s, v23.4s, v24.4s
	add v16.4s, v16.4s, v23.4s
	str q16, [x11, #0]
	str q16, [x11, #256]
	shl v23.4s, v4.4s, #26
	sri v23.4s, v4.4s, #6
	shl v21.4s, v4.4s, #21
	sri v21.4s, v4.4s, #11
	eor v23.16b, v23.16b, v21.16b
	shl v22.4s, v4.4s, #7
	sri v22.4s, v4.4s, #25
	eor v23.16b, v23.16b, v22.16b
	shl v24.4s, v0.4s, #30
	sri v24.4s, v0.4s, #2
	shl v21.4s, v0.4s, #19
	sri v21.4s, v0.4s, #13
	eor v24.16b, v24.16b, v21.16b
	shl v22.4s, v0.4s, #10
	sri v22.4s, v0.4s, #22
	eor v24.16b, v24.16b, v22.16b
	mov v25.16b, v6.16b
	bit v25.16b, v5.16b, v4.16b
	add v7.4s, v7.4s, v23.4s
	add v7.4s, v7.4s, v25.4s
	eor v23.16b, v0.16b, v1.16b
	bsl v23.16b, v2.16b, v0.16b
	add v24.4s, v24.4s, v23.4s
	add v3.4s, v3.4s, v7.4s
	add v24.4s, v24.4s, v7.4s
	mov v7.16b, v6.16b
	mov v6.16b, v5.16b
	mov v5.16b, v4.16b
	mov v4.16b, v3.16b
	mov v3.16b, v2.16b
	mov v2.16b, v1.16b
	mov v1.16b, v0.16b
	mov v0.16b, v24.16b
	add x11, x11, #16
	add x12, x12, #4
	sub x13, x13, #1
	cbnz x13, 25b
	sub x10, x10, #1
	cbnz x10, 24b
	zip1 v20.4s, v0.4s, v1.4s
	zip2 v21.4s, v0.4s, v1.4s
	zip1 v22.4s, v2.4s, v3.4s
	zip2 v23.4s, v2.4s, v3.4s
	zip1 v16.2d, v20.2d, v22.2d
	zip2 v17.2d, v20.2d, v22.2d
	zip1 v18.2d, v21.2d, v23.2d
	zip2 v19.2d, v21.2d, v23.2d
	add v16.4s, v16.4s, v28.4s
	rev32 v16.16b, v16.16b
	add v17.4s, v17.4s, v28.4s
	rev32 v17.16b, v17.16b
	add v18.4s, v18.4s, v28.4s
	rev32 v18.16b, v18.16b
	add v19.4s, v19.4s, v28.4s
	rev32 v19.16b, v19.16b
	str q16, [x0, #48]
	add x0, x0, x1
	str q17, [x0, #48]
	add x0, x0, x1
	str q18, [x0, #48]
	add x0, x0, x1
	str q19, [x0, #48]
	b 21f
20:
	str x19, [x4, #880]
	str x20, [x4, #888]
	str x21, [x4, #896]
	str x22, [x4, #904]
	str x23, [x4, #912]
	str x30, [x4, #920]
	str x24, [x4, #928]
	add x19, x4, #0
	add x20, x0, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x2, #46
	lsr x23, x23, #6
	ldr x9, [x19, #3072]
	str x9, [x19, #736]
	ldr x9, [x19, #3080]
	str x9, [x19, #744]
	ldr x9, [x19, #3088]
	str x9, [x19, #752]
	ldr x9, [x19, #3096]
	str x9, [x19, #760]
	movz x9, #0, lsl #0
	add x12, x19, #0
	lsl x10, x23, #3
26:
	str x9, [x12, #0]
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 26b
	add x12, x19, x22
	sub x12, x12, #26
	movz x9, #128, lsl #0
	strb w9, [x12, #0]
	lsl x12, x23, #6
	add x12, x19, x12
	sub x12, x12, #8
	add x9, x22, #38
	lsl x9, x9, #3
	rev x9, x9
	str x9, [x12, #0]
	movz x24, #4, lsl #0
27:
	ldr q16, [x19, #736]
	str q16, [x19, #704]
	ldr q16, [x19, #752]
	str q16, [x19, #720]
	ldrb w9, [x20, #19]
	strb w9, [x19, #0]
	ldr x9, [x20, #24]
	add x12, x19, #1
	str x9, [x12, #0]
	ldrb w9, [x20, #35]
	strb w9, [x19, #9]
	ldr w9, [x20, #36]
	add x12, x19, #10
	str w9, [x12, #0]
	ldr x9, [x20, #40]
	add x12, x19, #14
	str x9, [x12, #0]
	sub x10, x22, #48
	lsr x10, x10, #3
	add x11, x20, #48
	add x12, x19, #22
28:
	ldr x9, [x11, #0]
	str x9, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 28b
	add x0, x19, #704
	add x1, x19, #0
	add x2, x23, #0
	add x3, x19, #768
	bl {vg_sha256_compress}
	ldr w9, [x19, #704]
	rev w9, w9
	str w9, [x20, #48]
	ldr w9, [x19, #708]
	rev w9, w9
	str w9, [x20, #52]
	ldr w9, [x19, #712]
	rev w9, w9
	str w9, [x20, #56]
	ldr w9, [x19, #716]
	rev w9, w9
	str w9, [x20, #60]
	add x20, x20, x21
	sub x24, x24, #1
	cbnz x24, 27b
	ldr x20, [x19, #888]
	ldr x21, [x19, #896]
	ldr x22, [x19, #904]
	ldr x23, [x19, #912]
	ldr x30, [x19, #920]
	ldr x24, [x19, #928]
	ldr x19, [x19, #880]
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
