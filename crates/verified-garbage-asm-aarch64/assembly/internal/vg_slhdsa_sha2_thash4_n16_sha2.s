// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16_sha2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16_sha2:
	sub x14, x2, #64
	cbnz x14, 20f
	b 21f
20:
	sub x14, x2, #80
21:
	cbnz x14, 22f
	adrp x9, {VG_SHA256_K}
	add x9, x9, {VG_SHA256_K}
	adrp x13, {VG_SLHDSA_SHA2_F}
	add x13, x13, {VG_SLHDSA_SHA2_F}
	ldr q28, [x4, #3072]
	ldr q29, [x4, #3088]
	movz x11, #2, lsl #0
24:
	add x12, x0, x1
	ldr q24, [x13, #0]
	sub x14, x2, #64
	cbnz x14, 25f
	ldr q7, [x13, #16]
	mov v23.16b, v7.16b
	ldr q26, [x13, #32]
	b 26f
25:
	ldr q7, [x0, #64]
	ldr q23, [x12, #64]
	ldr q26, [x13, #48]
26:
	ldr q4, [x0, #16]
	ldr q5, [x0, #32]
	ldr q6, [x0, #48]
	tbl v4.16b, {v4.16b, v5.16b}, v24.16b
	ext v5.16b, v5.16b, v6.16b, #10
	ext v6.16b, v6.16b, v7.16b, #10
	ext v7.16b, v7.16b, v26.16b, #10
	rev32 v7.16b, v7.16b
	mov v0.16b, v28.16b
	mov v1.16b, v29.16b
	rev32 v4.16b, v4.16b
	rev32 v5.16b, v5.16b
	rev32 v6.16b, v6.16b
	ldr q20, [x12, #16]
	ldr q21, [x12, #32]
	ldr q22, [x12, #48]
	tbl v20.16b, {v20.16b, v21.16b}, v24.16b
	ext v21.16b, v21.16b, v22.16b, #10
	ext v22.16b, v22.16b, v23.16b, #10
	ext v23.16b, v23.16b, v26.16b, #10
	rev32 v23.16b, v23.16b
	mov v16.16b, v28.16b
	mov v17.16b, v29.16b
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	rev32 v22.16b, v22.16b
	movz x10, #4, lsl #0
27:
	sub x14, x10, #4
	cbnz x14, 28f
	ldr q24, [x9, #0]
	ldr q25, [x9, #16]
	ldr q26, [x9, #32]
	ldr q27, [x9, #48]
	b 29f
28:
	sub x14, x10, #3
	cbnz x14, 210f
	ldr q24, [x9, #64]
	ldr q25, [x9, #80]
	ldr q26, [x9, #96]
	ldr q27, [x9, #112]
	b 211f
210:
	sub x14, x10, #2
	cbnz x14, 212f
	ldr q24, [x9, #128]
	ldr q25, [x9, #144]
	ldr q26, [x9, #160]
	ldr q27, [x9, #176]
	b 213f
212:
	ldr q24, [x9, #192]
	ldr q25, [x9, #208]
	ldr q26, [x9, #224]
	ldr q27, [x9, #240]
213:
211:
29:
	add v3.4s, v24.4s, v4.4s
	mov v2.16b, v0.16b
	add v19.4s, v24.4s, v20.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v4.4s, v5.4s
	sha256su0 v20.4s, v21.4s
	sha256su1 v4.4s, v6.4s, v7.4s
	sha256su1 v20.4s, v22.4s, v23.4s
	add v3.4s, v25.4s, v5.4s
	mov v2.16b, v0.16b
	add v19.4s, v25.4s, v21.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v5.4s, v6.4s
	sha256su0 v21.4s, v22.4s
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256su1 v21.4s, v23.4s, v20.4s
	add v3.4s, v26.4s, v6.4s
	mov v2.16b, v0.16b
	add v19.4s, v26.4s, v22.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v6.4s, v7.4s
	sha256su0 v22.4s, v23.4s
	sha256su1 v6.4s, v4.4s, v5.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	add v3.4s, v27.4s, v7.4s
	mov v2.16b, v0.16b
	add v19.4s, v27.4s, v23.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v7.4s, v4.4s
	sha256su0 v23.4s, v20.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	sha256su1 v23.4s, v21.4s, v22.4s
	sub x10, x10, #1
	cbnz x10, 27b
	add v0.4s, v0.4s, v28.4s
	rev32 v0.16b, v0.16b
	str q0, [x0, #48]
	add v16.4s, v16.4s, v28.4s
	rev32 v16.16b, v16.16b
	str q16, [x12, #48]
	add x0, x12, x1
	sub x11, x11, #1
	cbnz x11, 24b
	b 23f
22:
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
214:
	str x9, [x12, #0]
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 214b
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
215:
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
216:
	ldr x9, [x11, #0]
	str x9, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 216b
	add x0, x19, #704
	add x1, x19, #0
	add x2, x23, #0
	add x3, x19, #768
	bl {vg_sha256_compress_sha2}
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
	cbnz x24, 215b
	ldr x20, [x19, #888]
	ldr x21, [x19, #896]
	ldr x22, [x19, #904]
	ldr x23, [x19, #912]
	ldr x30, [x19, #920]
	ldr x24, [x19, #928]
	ldr x19, [x19, #880]
23:
	ret
	.p2align 6
