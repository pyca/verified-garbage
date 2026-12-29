// The functions of `src/internal/vg_slhdsa_shake_thash4_n32_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub x13, x2, #96
	movz x14, #32, lsl #0
	bic x14, x13, x14, ror #0
	cbz x14, 20f
	str x30, [x4, #928]
	bl {vg_slhdsa_shake_thash_start}
22:
	bl {vg_slhdsa_shake_thash_absorb}
	bl {vg_keccak_f1600_x2_sha3}
	add x1, x19, #400
	add x1, x1, #400
	add x0, x19, #400
	bl {vg_keccak_f1600_x2_sha3}
	cbz x27, 22b
	bl {vg_slhdsa_shake_thash_finish_n32}
	ldr x30, [x9, #928]
	b 21f
20:
	add x16, x4, #400
	str x19, [x16, #0]
	str x20, [x16, #8]
	str x21, [x16, #16]
	str x22, [x16, #24]
	str x23, [x16, #32]
	str x24, [x16, #40]
	str x25, [x16, #48]
	str x26, [x16, #56]
	str x27, [x16, #64]
	str x30, [x16, #72]
	str q8, [x4, #480]
	str q9, [x4, #496]
	str q10, [x4, #512]
	str q11, [x4, #528]
	str q12, [x4, #544]
	str q13, [x4, #560]
	str q14, [x4, #576]
	str q15, [x4, #592]
	add x9, x0, x1
	add x10, x9, x1
	movz x11, #0, lsl #0
	str x0, [x4, #336]
	str x1, [x4, #344]
	str x10, [x4, #352]
	str x11, [x4, #360]
	str x13, [x4, #368]
	ldr q25, [x0, #0]
	ldr q26, [x9, #0]
	trn1 v0.2d, v25.2d, v26.2d
	trn2 v1.2d, v25.2d, v26.2d
	ldr q25, [x0, #16]
	ldr q26, [x9, #16]
	trn1 v2.2d, v25.2d, v26.2d
	trn2 v3.2d, v25.2d, v26.2d
	ldr q25, [x0, #32]
	ldr q26, [x9, #32]
	trn1 v4.2d, v25.2d, v26.2d
	trn2 v5.2d, v25.2d, v26.2d
	ldr q25, [x0, #48]
	ldr q26, [x9, #48]
	trn1 v6.2d, v25.2d, v26.2d
	trn2 v7.2d, v25.2d, v26.2d
	ldr q25, [x0, #64]
	ldr q26, [x9, #64]
	trn1 v8.2d, v25.2d, v26.2d
	trn2 v9.2d, v25.2d, v26.2d
	ldr q25, [x0, #80]
	ldr q26, [x9, #80]
	trn1 v10.2d, v25.2d, v26.2d
	trn2 v11.2d, v25.2d, v26.2d
	movz x11, #0, lsl #0
	dup v17.2d, x11
	movz x11, #0, lsl #0
	dup v18.2d, x11
	movz x11, #0, lsl #0
	dup v19.2d, x11
	movz x11, #0, lsl #0
	dup v20.2d, x11
	movz x11, #0, lsl #0
	dup v21.2d, x11
	movz x11, #0, lsl #0
	dup v22.2d, x11
	movz x11, #0, lsl #0
	dup v23.2d, x11
	movz x11, #0, lsl #0
	dup v24.2d, x11
	cbz x13, 23f
	ldr q25, [x0, #96]
	ldr q26, [x9, #96]
	trn1 v12.2d, v25.2d, v26.2d
	trn2 v13.2d, v25.2d, v26.2d
	ldr q25, [x0, #112]
	ldr q26, [x9, #112]
	trn1 v14.2d, v25.2d, v26.2d
	trn2 v15.2d, v25.2d, v26.2d
	movz x11, #32768, lsl #48
	add x11, x11, #31
	dup v16.2d, x11
	b 24f
23:
	movz x11, #31, lsl #0
	dup v12.2d, x11
	movz x11, #0, lsl #0
	dup v13.2d, x11
	movz x11, #0, lsl #0
	dup v14.2d, x11
	movz x11, #0, lsl #0
	dup v15.2d, x11
	movz x11, #32768, lsl #48
	dup v16.2d, x11
24:
	add x17, x4, #0
25:
	ldr x16, [x17, #360]
	str x16, [x17, #32]
	ldr x16, [x17, #352]
	ldr x0, [x16, #0]
	ldr x1, [x16, #8]
	ror x1, x1, #18
	ldr x2, [x16, #16]
	ror x2, x2, #33
	ldr x3, [x16, #24]
	ldr x4, [x16, #32]
	ror x4, x4, #33
	ldr x5, [x16, #40]
	ror x5, x5, #28
	ldr x6, [x16, #48]
	ror x6, x6, #38
	ldr x7, [x16, #56]
	ror x7, x7, #18
	ldr x8, [x16, #64]
	ror x8, x8, #28
	ldr x9, [x16, #72]
	ror x9, x9, #18
	ldr x10, [x16, #80]
	ror x10, x10, #56
	ldr x11, [x16, #88]
	ror x11, x11, #31
	movz x20, #0, lsl #0
	ror x20, x20, #41
	movz x21, #0, lsl #0
	ror x21, x21, #56
	movz x22, #0, lsl #0
	ror x22, x22, #23
	movz x23, #0, lsl #0
	ror x23, x23, #31
	movz x24, #0, lsl #0
	ror x24, x24, #19
	movz x25, #0, lsl #0
	ror x25, x25, #21
	movz x26, #0, lsl #0
	ror x26, x26, #31
	movz x27, #0, lsl #0
	ror x27, x27, #19
	ldr x19, [x17, #368]
	cbz x19, 26f
	ldr x12, [x16, #96]
	ror x12, x12, #49
	ldr x13, [x16, #104]
	ror x13, x13, #31
	ldr x14, [x16, #112]
	ror x14, x14, #49
	ldr x15, [x16, #120]
	ror x15, x15, #60
	movz x19, #32768, lsl #48
	add x19, x19, #31
	b 27f
26:
	movz x12, #31, lsl #0
	ror x12, x12, #49
	movz x13, #0, lsl #0
	ror x13, x13, #31
	movz x14, #0, lsl #0
	ror x14, x14, #49
	movz x15, #0, lsl #0
	ror x15, x15, #60
	movz x19, #32768, lsl #48
27:
	dup v31.2d, x17
	bl {vg_keccak_f1600_x2half_x1_sha3}
	ldr x16, [x17, #352]
	str x0, [x16, #64]
	ror x1, x1, #46
	str x1, [x16, #72]
	ror x2, x2, #31
	str x2, [x16, #80]
	str x3, [x16, #88]
	ldr x5, [x17, #344]
	add x16, x16, x5
	str x16, [x17, #352]
	ldr x16, [x17, #360]
	add x5, x16, #1
	str x5, [x17, #360]
	cbz x16, 25b
	ldr x0, [x17, #336]
	ldr x9, [x17, #344]
	add x9, x0, x9
	trn1 v25.2d, v0.2d, v1.2d
	trn2 v26.2d, v0.2d, v1.2d
	str q25, [x0, #64]
	str q26, [x9, #64]
	trn1 v25.2d, v2.2d, v3.2d
	trn2 v26.2d, v2.2d, v3.2d
	str q25, [x0, #80]
	str q26, [x9, #80]
	add x16, x17, #400
	ldr x19, [x16, #0]
	ldr x20, [x16, #8]
	ldr x21, [x16, #16]
	ldr x22, [x16, #24]
	ldr x23, [x16, #32]
	ldr x24, [x16, #40]
	ldr x25, [x16, #48]
	ldr x26, [x16, #56]
	ldr x27, [x16, #64]
	ldr x30, [x16, #72]
	ldr q8, [x17, #480]
	ldr q9, [x17, #496]
	ldr q10, [x17, #512]
	ldr q11, [x17, #528]
	ldr q12, [x17, #544]
	ldr q13, [x17, #560]
	ldr q14, [x17, #576]
	ldr q15, [x17, #592]
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
