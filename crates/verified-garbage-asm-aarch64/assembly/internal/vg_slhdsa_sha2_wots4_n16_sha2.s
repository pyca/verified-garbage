// The functions of `src/internal/vg_slhdsa_sha2_wots4_n16_sha2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_wots4_n16_sha2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1024]
	str x20, [x0, #1032]
	str x21, [x0, #1040]
	str x22, [x0, #1048]
	str x23, [x0, #1056]
	str x24, [x0, #1064]
	str x30, [x0, #1072]
	add x19, x0, #0
	add x20, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	add x10, x20, #0
	rev w9, w10
	str w9, [x19, #3172]
	rev w9, w10
	str w9, [x19, #3684]
	movz w9, #256, lsl #16
	str w9, [x19, #3680]
	movz w9, #0, lsl #16
	str w9, [x19, #3688]
	movz w9, #0, lsl #16
	str w9, [x19, #3692]
	add x10, x20, #1
	rev w9, w10
	str w9, [x19, #3300]
	rev w9, w10
	str w9, [x19, #5892]
	movz w9, #256, lsl #16
	str w9, [x19, #5888]
	movz w9, #0, lsl #16
	str w9, [x19, #5896]
	movz w9, #0, lsl #16
	str w9, [x19, #5900]
	add x10, x20, #2
	rev w9, w10
	str w9, [x19, #3428]
	rev w9, w10
	str w9, [x19, #8100]
	movz w9, #256, lsl #16
	str w9, [x19, #8096]
	movz w9, #0, lsl #16
	str w9, [x19, #8104]
	movz w9, #0, lsl #16
	str w9, [x19, #8108]
	add x10, x20, #3
	rev w9, w10
	str w9, [x19, #3556]
	rev w9, w10
	str w9, [x19, #10308]
	movz w9, #256, lsl #16
	str w9, [x19, #10304]
	movz w9, #0, lsl #16
	str w9, [x19, #10312]
	movz w9, #0, lsl #16
	str w9, [x19, #10316]
	movz x21, #0, lsl #0
20:
	movz w9, #1280, lsl #16
	str w9, [x19, #3168]
	rev w9, w21
	str w9, [x19, #3176]
	movz w9, #0, lsl #16
	str w9, [x19, #3180]
	ldr q16, [x19, #1664]
	str q16, [x19, #3184]
	movz w9, #1280, lsl #16
	str w9, [x19, #3296]
	rev w9, w21
	str w9, [x19, #3304]
	movz w9, #0, lsl #16
	str w9, [x19, #3308]
	ldr q16, [x19, #1664]
	str q16, [x19, #3312]
	movz w9, #1280, lsl #16
	str w9, [x19, #3424]
	rev w9, w21
	str w9, [x19, #3432]
	movz w9, #0, lsl #16
	str w9, [x19, #3436]
	ldr q16, [x19, #1664]
	str q16, [x19, #3440]
	movz w9, #1280, lsl #16
	str w9, [x19, #3552]
	rev w9, w21
	str w9, [x19, #3560]
	movz w9, #0, lsl #16
	str w9, [x19, #3564]
	ldr q16, [x19, #1664]
	str q16, [x19, #3568]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #64, lsl #0
	add x3, x0, #48
	add x4, x19, #0
	bl {vg_slhdsa_sha2_thash4_n16_sha2}
	movz w9, #0, lsl #16
	str w9, [x19, #3168]
	movz w9, #0, lsl #16
	str w9, [x19, #3296]
	movz w9, #0, lsl #16
	str w9, [x19, #3424]
	movz w9, #0, lsl #16
	str w9, [x19, #3552]
	movz x22, #0, lsl #0
	adrp x9, {VG_SHA256_K}
	add x9, x9, {VG_SHA256_K}
	adrp x13, {VG_SLHDSA_SHA2_CHAIN}
	add x13, x13, {VG_SLHDSA_SHA2_CHAIN}
	add x0, x19, #3136
	add x12, x19, #3264
	add x11, x19, x21
	ldrb w11, [x11, #1856]
	lsl x14, x21, #4
	add x3, x14, x24
	movn x15, #0, lsl #0
	add x14, x20, #0
	subs x14, x14, x23
	csel x4, x11, x15, eq
	add x14, x20, #1
	subs x14, x14, x23
	csel x5, x11, x15, eq
	lsl x14, x21, #16
	dup v29.4s, w4
	dup v30.4s, w5
	movi v31.2d, #0
	fmov s27, w14
	ldr q28, [x19, #3072]
	ldr q1, [x19, #3088]
	ldr q26, [x3, #0]
	rev32 v26.16b, v26.16b
	ldr q24, [x13, #0]
	ldr q4, [x0, #16]
	ldr q5, [x0, #32]
	tbl v4.16b, {v4.16b, v5.16b}, v24.16b
	rev32 v4.16b, v4.16b
	ldr q20, [x12, #16]
	ldr q21, [x12, #32]
	tbl v20.16b, {v20.16b, v21.16b}, v24.16b
	rev32 v20.16b, v20.16b
	mov v17.16b, v1.16b
	mov v0.16b, v28.16b
	mov v16.16b, v28.16b
	ldr q2, [x9, #0]
	add v3.4s, v2.4s, v4.4s
	add v19.4s, v2.4s, v20.4s
	mov v2.16b, v0.16b
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v4.4s, v27.4s
	sha256su0 v20.4s, v27.4s
	stp q0, q1, [x19, #0]
	stp q16, q17, [x19, #32]
	stp q4, q20, [x19, #64]
	ldr q0, [x0, #48]
	rev32 v0.16b, v0.16b
	ldr q16, [x12, #48]
	rev32 v16.16b, v16.16b
	ldr q24, [x13, #16]
	ldr q25, [x13, #32]
	movz x10, #15, lsl #0
21:
	ldr q18, [x13, #48]
	ldr q7, [x13, #64]
	ldp q4, q20, [x19, #64]
	tbl v22.16b, {v16.16b}, v25.16b
	cmeq v2.4s, v29.4s, v31.4s
	cmeq v3.4s, v30.4s, v31.4s
	tbl v5.16b, {v0.16b}, v24.16b
	tbl v21.16b, {v16.16b}, v24.16b
	tbl v6.16b, {v0.16b}, v25.16b
	bit v26.16b, v0.16b, v2.16b
	ldp q0, q1, [x19, #0]
	orr v5.16b, v5.16b, v27.16b
	orr v21.16b, v21.16b, v27.16b
	orr v6.16b, v6.16b, v18.16b
	bit v26.16b, v16.16b, v3.16b
	ldr q2, [x9, #16]
	mov v23.16b, v7.16b
	sha256su1 v4.4s, v6.4s, v7.4s
	add v19.4s, v2.4s, v21.4s
	add v3.4s, v2.4s, v5.4s
	mov v2.16b, v0.16b
	orr v22.16b, v22.16b, v18.16b
	ldp q16, q17, [x19, #32]
	sha256h q0, q1, v3.4s
	sha256su0 v21.4s, v22.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v20.4s, v22.4s, v23.4s
	mov v18.16b, v16.16b
	ldr q2, [x9, #32]
	sha256su1 v21.4s, v23.4s, v20.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v2.4s, v6.4s
	add v19.4s, v2.4s, v22.4s
	sha256su0 v22.4s, v23.4s
	mov v18.16b, v16.16b
	sha256su0 v5.4s, v6.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #48]
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	add v19.4s, v2.4s, v23.4s
	sha256h q16, q17, v19.4s
	add v3.4s, v2.4s, v7.4s
	sha256su0 v6.4s, v7.4s
	sha256su0 v23.4s, v20.4s
	mov v2.16b, v0.16b
	sha256su1 v23.4s, v21.4s, v22.4s
	sha256h2 q17, q18, v19.4s
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #64]
	add v19.4s, v2.4s, v20.4s
	add v3.4s, v2.4s, v4.4s
	sha256su1 v6.4s, v4.4s, v5.4s
	sha256su0 v7.4s, v4.4s
	sha256su0 v20.4s, v21.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	mov v2.16b, v0.16b
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q1, q2, v3.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v4.4s, v5.4s
	ldr q2, [x9, #80]
	add v19.4s, v2.4s, v21.4s
	add v3.4s, v2.4s, v5.4s
	sha256su0 v21.4s, v22.4s
	sha256su1 v4.4s, v6.4s, v7.4s
	mov v2.16b, v0.16b
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256su0 v5.4s, v6.4s
	ldr q2, [x9, #96]
	sha256su1 v20.4s, v22.4s, v23.4s
	add v3.4s, v2.4s, v6.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	add v19.4s, v2.4s, v22.4s
	sha256su0 v22.4s, v23.4s
	mov v2.16b, v0.16b
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256su0 v6.4s, v7.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #112]
	add v19.4s, v2.4s, v23.4s
	add v3.4s, v2.4s, v7.4s
	sha256h q16, q17, v19.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q17, q18, v19.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v21.4s, v23.4s, v20.4s
	mov v18.16b, v16.16b
	ldr q2, [x9, #128]
	add v19.4s, v2.4s, v20.4s
	sha256h q16, q17, v19.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	add v3.4s, v2.4s, v4.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #144]
	sha256h2 q17, q18, v19.4s
	sha256su0 v23.4s, v20.4s
	sha256su1 v6.4s, v4.4s, v5.4s
	add v19.4s, v2.4s, v21.4s
	mov v18.16b, v16.16b
	add v3.4s, v2.4s, v5.4s
	mov v2.16b, v0.16b
	sha256su0 v7.4s, v4.4s
	sha256h q16, q17, v19.4s
	sha256h q0, q1, v3.4s
	sha256su0 v4.4s, v5.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #160]
	add v3.4s, v2.4s, v6.4s
	sha256h2 q17, q18, v19.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	mov v18.16b, v16.16b
	sha256su1 v4.4s, v6.4s, v7.4s
	add v19.4s, v2.4s, v22.4s
	sha256h q16, q17, v19.4s
	mov v2.16b, v0.16b
	sha256su1 v23.4s, v21.4s, v22.4s
	sha256h q0, q1, v3.4s
	sha256h2 q17, q18, v19.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #176]
	sha256su0 v20.4s, v21.4s
	add v3.4s, v2.4s, v7.4s
	add v19.4s, v2.4s, v23.4s
	sha256su1 v20.4s, v22.4s, v23.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256su0 v21.4s, v22.4s
	mov v18.16b, v16.16b
	sha256h q16, q17, v19.4s
	sha256su0 v5.4s, v6.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256h2 q17, q18, v19.4s
	ldr q2, [x9, #192]
	add v19.4s, v2.4s, v20.4s
	add v3.4s, v2.4s, v4.4s
	mov v2.16b, v0.16b
	sha256su0 v6.4s, v7.4s
	sha256h q0, q1, v3.4s
	sha256su1 v21.4s, v23.4s, v20.4s
	mov v18.16b, v16.16b
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	ldr q2, [x9, #208]
	sha256su0 v22.4s, v23.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	sha256su1 v6.4s, v4.4s, v5.4s
	add v19.4s, v2.4s, v21.4s
	add v3.4s, v2.4s, v5.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	ldr q2, [x9, #224]
	sha256su0 v7.4s, v4.4s
	sha256h q16, q17, v19.4s
	add v3.4s, v2.4s, v6.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	add v19.4s, v2.4s, v22.4s
	sha256su0 v23.4s, v20.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v23.4s, v21.4s, v22.4s
	ldr q2, [x9, #240]
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v2.4s, v7.4s
	add v19.4s, v2.4s, v23.4s
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	ldr q2, [x13, #80]
	add v27.4s, v27.4s, v2.4s
	ldr q3, [x13, #96]
	add v16.4s, v16.4s, v28.4s
	add v0.4s, v0.4s, v28.4s
	add v31.4s, v31.4s, v3.4s
	sub x10, x10, #1
	cbnz x10, 21b
	cmeq v2.4s, v29.4s, v31.4s
	cmeq v3.4s, v30.4s, v31.4s
	bit v26.16b, v0.16b, v2.16b
	bit v26.16b, v16.16b, v3.16b
	rev32 v26.16b, v26.16b
	str q26, [x3, #0]
	rev32 v0.16b, v0.16b
	str q0, [x0, #48]
	rev32 v16.16b, v16.16b
	str q16, [x12, #48]
	adrp x9, {VG_SHA256_K}
	add x9, x9, {VG_SHA256_K}
	adrp x13, {VG_SLHDSA_SHA2_CHAIN}
	add x13, x13, {VG_SLHDSA_SHA2_CHAIN}
	add x0, x19, #3392
	add x12, x19, #3520
	add x11, x19, x21
	ldrb w11, [x11, #1856]
	lsl x14, x21, #4
	add x3, x14, x24
	movn x15, #0, lsl #0
	add x14, x20, #2
	subs x14, x14, x23
	csel x4, x11, x15, eq
	add x14, x20, #3
	subs x14, x14, x23
	csel x5, x11, x15, eq
	lsl x14, x21, #16
	dup v29.4s, w4
	dup v30.4s, w5
	movi v31.2d, #0
	fmov s27, w14
	ldr q28, [x19, #3072]
	ldr q1, [x19, #3088]
	ldr q26, [x3, #0]
	rev32 v26.16b, v26.16b
	ldr q24, [x13, #0]
	ldr q4, [x0, #16]
	ldr q5, [x0, #32]
	tbl v4.16b, {v4.16b, v5.16b}, v24.16b
	rev32 v4.16b, v4.16b
	ldr q20, [x12, #16]
	ldr q21, [x12, #32]
	tbl v20.16b, {v20.16b, v21.16b}, v24.16b
	rev32 v20.16b, v20.16b
	mov v17.16b, v1.16b
	mov v0.16b, v28.16b
	mov v16.16b, v28.16b
	ldr q2, [x9, #0]
	add v3.4s, v2.4s, v4.4s
	add v19.4s, v2.4s, v20.4s
	mov v2.16b, v0.16b
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v4.4s, v27.4s
	sha256su0 v20.4s, v27.4s
	stp q0, q1, [x19, #0]
	stp q16, q17, [x19, #32]
	stp q4, q20, [x19, #64]
	ldr q0, [x0, #48]
	rev32 v0.16b, v0.16b
	ldr q16, [x12, #48]
	rev32 v16.16b, v16.16b
	ldr q24, [x13, #16]
	ldr q25, [x13, #32]
	movz x10, #15, lsl #0
22:
	ldr q18, [x13, #48]
	ldr q7, [x13, #64]
	ldp q4, q20, [x19, #64]
	tbl v22.16b, {v16.16b}, v25.16b
	cmeq v2.4s, v29.4s, v31.4s
	cmeq v3.4s, v30.4s, v31.4s
	tbl v5.16b, {v0.16b}, v24.16b
	tbl v21.16b, {v16.16b}, v24.16b
	tbl v6.16b, {v0.16b}, v25.16b
	bit v26.16b, v0.16b, v2.16b
	ldp q0, q1, [x19, #0]
	orr v5.16b, v5.16b, v27.16b
	orr v21.16b, v21.16b, v27.16b
	orr v6.16b, v6.16b, v18.16b
	bit v26.16b, v16.16b, v3.16b
	ldr q2, [x9, #16]
	mov v23.16b, v7.16b
	sha256su1 v4.4s, v6.4s, v7.4s
	add v19.4s, v2.4s, v21.4s
	add v3.4s, v2.4s, v5.4s
	mov v2.16b, v0.16b
	orr v22.16b, v22.16b, v18.16b
	ldp q16, q17, [x19, #32]
	sha256h q0, q1, v3.4s
	sha256su0 v21.4s, v22.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v20.4s, v22.4s, v23.4s
	mov v18.16b, v16.16b
	ldr q2, [x9, #32]
	sha256su1 v21.4s, v23.4s, v20.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v2.4s, v6.4s
	add v19.4s, v2.4s, v22.4s
	sha256su0 v22.4s, v23.4s
	mov v18.16b, v16.16b
	sha256su0 v5.4s, v6.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #48]
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	add v19.4s, v2.4s, v23.4s
	sha256h q16, q17, v19.4s
	add v3.4s, v2.4s, v7.4s
	sha256su0 v6.4s, v7.4s
	sha256su0 v23.4s, v20.4s
	mov v2.16b, v0.16b
	sha256su1 v23.4s, v21.4s, v22.4s
	sha256h2 q17, q18, v19.4s
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #64]
	add v19.4s, v2.4s, v20.4s
	add v3.4s, v2.4s, v4.4s
	sha256su1 v6.4s, v4.4s, v5.4s
	sha256su0 v7.4s, v4.4s
	sha256su0 v20.4s, v21.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	mov v2.16b, v0.16b
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	sha256h2 q1, q2, v3.4s
	sha256h2 q17, q18, v19.4s
	sha256su0 v4.4s, v5.4s
	ldr q2, [x9, #80]
	add v19.4s, v2.4s, v21.4s
	add v3.4s, v2.4s, v5.4s
	sha256su0 v21.4s, v22.4s
	sha256su1 v4.4s, v6.4s, v7.4s
	mov v2.16b, v0.16b
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	sha256su0 v5.4s, v6.4s
	ldr q2, [x9, #96]
	sha256su1 v20.4s, v22.4s, v23.4s
	add v3.4s, v2.4s, v6.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	add v19.4s, v2.4s, v22.4s
	sha256su0 v22.4s, v23.4s
	mov v2.16b, v0.16b
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256su0 v6.4s, v7.4s
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #112]
	add v19.4s, v2.4s, v23.4s
	add v3.4s, v2.4s, v7.4s
	sha256h q16, q17, v19.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q17, q18, v19.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v21.4s, v23.4s, v20.4s
	mov v18.16b, v16.16b
	ldr q2, [x9, #128]
	add v19.4s, v2.4s, v20.4s
	sha256h q16, q17, v19.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	add v3.4s, v2.4s, v4.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #144]
	sha256h2 q17, q18, v19.4s
	sha256su0 v23.4s, v20.4s
	sha256su1 v6.4s, v4.4s, v5.4s
	add v19.4s, v2.4s, v21.4s
	mov v18.16b, v16.16b
	add v3.4s, v2.4s, v5.4s
	mov v2.16b, v0.16b
	sha256su0 v7.4s, v4.4s
	sha256h q16, q17, v19.4s
	sha256h q0, q1, v3.4s
	sha256su0 v4.4s, v5.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #160]
	add v3.4s, v2.4s, v6.4s
	sha256h2 q17, q18, v19.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	mov v18.16b, v16.16b
	sha256su1 v4.4s, v6.4s, v7.4s
	add v19.4s, v2.4s, v22.4s
	sha256h q16, q17, v19.4s
	mov v2.16b, v0.16b
	sha256su1 v23.4s, v21.4s, v22.4s
	sha256h q0, q1, v3.4s
	sha256h2 q17, q18, v19.4s
	sha256h2 q1, q2, v3.4s
	ldr q2, [x9, #176]
	sha256su0 v20.4s, v21.4s
	add v3.4s, v2.4s, v7.4s
	add v19.4s, v2.4s, v23.4s
	sha256su1 v20.4s, v22.4s, v23.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256su0 v21.4s, v22.4s
	mov v18.16b, v16.16b
	sha256h q16, q17, v19.4s
	sha256su0 v5.4s, v6.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v5.4s, v7.4s, v4.4s
	sha256h2 q17, q18, v19.4s
	ldr q2, [x9, #192]
	add v19.4s, v2.4s, v20.4s
	add v3.4s, v2.4s, v4.4s
	mov v2.16b, v0.16b
	sha256su0 v6.4s, v7.4s
	sha256h q0, q1, v3.4s
	sha256su1 v21.4s, v23.4s, v20.4s
	mov v18.16b, v16.16b
	sha256h2 q1, q2, v3.4s
	sha256h q16, q17, v19.4s
	ldr q2, [x9, #208]
	sha256su0 v22.4s, v23.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	sha256su1 v6.4s, v4.4s, v5.4s
	add v19.4s, v2.4s, v21.4s
	add v3.4s, v2.4s, v5.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v22.4s, v20.4s, v21.4s
	ldr q2, [x9, #224]
	sha256su0 v7.4s, v4.4s
	sha256h q16, q17, v19.4s
	add v3.4s, v2.4s, v6.4s
	sha256su1 v7.4s, v5.4s, v6.4s
	sha256h2 q17, q18, v19.4s
	mov v18.16b, v16.16b
	add v19.4s, v2.4s, v22.4s
	sha256su0 v23.4s, v20.4s
	mov v2.16b, v0.16b
	sha256h q0, q1, v3.4s
	sha256h2 q1, q2, v3.4s
	sha256su1 v23.4s, v21.4s, v22.4s
	ldr q2, [x9, #240]
	sha256h q16, q17, v19.4s
	sha256h2 q17, q18, v19.4s
	add v3.4s, v2.4s, v7.4s
	add v19.4s, v2.4s, v23.4s
	sha256h q0, q1, v3.4s
	sha256h q16, q17, v19.4s
	ldr q2, [x13, #80]
	add v27.4s, v27.4s, v2.4s
	ldr q3, [x13, #96]
	add v16.4s, v16.4s, v28.4s
	add v0.4s, v0.4s, v28.4s
	add v31.4s, v31.4s, v3.4s
	sub x10, x10, #1
	cbnz x10, 22b
	cmeq v2.4s, v29.4s, v31.4s
	cmeq v3.4s, v30.4s, v31.4s
	bit v26.16b, v0.16b, v2.16b
	bit v26.16b, v16.16b, v3.16b
	rev32 v26.16b, v26.16b
	str q26, [x3, #0]
	rev32 v0.16b, v0.16b
	str q0, [x0, #48]
	rev32 v16.16b, v16.16b
	str q16, [x12, #48]
	add x10, x21, #0
	lsl x10, x10, #4
	add x10, x10, x19
	ldr q16, [x19, #3184]
	str q16, [x10, #3696]
	ldr q16, [x19, #3312]
	str q16, [x10, #5904]
	ldr q16, [x19, #3440]
	str q16, [x10, #8112]
	ldr q16, [x19, #3568]
	str q16, [x10, #10320]
	add x21, x21, #1
	sub x9, x21, #35
	cbnz x9, 20b
	add x0, x19, #3648
	movz x1, #2208, lsl #0
	movz x2, #608, lsl #0
	add x3, x0, #48
	add x4, x19, #0
	bl {vg_slhdsa_sha2_thash4_n16_sha2}
	add x10, x20, #0
	lsl x10, x10, #4
	add x10, x10, x19
	ldr q16, [x19, #3696]
	str q16, [x10, #12480]
	ldr q16, [x19, #5904]
	str q16, [x10, #12496]
	ldr q16, [x19, #8112]
	str q16, [x10, #12512]
	ldr q16, [x19, #10320]
	str q16, [x10, #12528]
	ldr x20, [x19, #1032]
	ldr x21, [x19, #1040]
	ldr x22, [x19, #1048]
	ldr x23, [x19, #1056]
	ldr x24, [x19, #1064]
	ldr x30, [x19, #1072]
	ldr x19, [x19, #1024]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
