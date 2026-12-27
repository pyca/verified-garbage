// The functions of `src/mldsa87.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_keygen_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_mask3_sha3}
	add x16, x16, {vg_mldsa_mask3_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_keygen_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #176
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
	add sp, sp, #176
	ret
	.p2align 6

vg_mldsa87_keygen_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_mask3_sha3}
	add x16, x16, {vg_mldsa_mask3_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_keygen_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #176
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
	add sp, sp, #176
	ret
	.p2align 6

vg_mldsa87_keygen:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_mask3}
	add x16, x16, {vg_mldsa_mask3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb}
	str x16, [sp, #40]
	bl {vg_mldsa87_keygen_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #176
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
	add sp, sp, #176
	ret
	.p2align 6

vg_mldsa87_pk_tr_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x3, x2, #0
	add x2, x1, #0
	str x24, [x3, #840]
	str x25, [x3, #848]
	str x26, [x3, #856]
	str x27, [x3, #864]
	str x30, [x3, #872]
	add x25, x0, #0
	add x27, x2, #0
	add x26, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x25, #0
	movz x4, #2592, lsl #0
	bl {vg_keccak_absorb_scratch_sha3}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x4, x26, #200
	movz x3, #31, lsl #0
	bl {vg_keccak_pad_scratch_sha3}
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x27, #0
	movz x4, #64, lsl #0
	bl {vg_keccak_squeeze_scratch_sha3}
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #80
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	str q31, [x9, #64]
	add sp, sp, #80
	ret
	.p2align 6

vg_mldsa87_pk_tr:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x3, x2, #0
	add x2, x1, #0
	str x24, [x3, #840]
	str x25, [x3, #848]
	str x26, [x3, #856]
	str x27, [x3, #864]
	str x30, [x3, #872]
	add x25, x0, #0
	add x27, x2, #0
	add x26, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x25, #0
	movz x4, #2592, lsl #0
	bl {vg_keccak_absorb_scratch}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x4, x26, #200
	movz x3, #31, lsl #0
	bl {vg_keccak_pad_scratch}
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x27, #0
	movz x4, #64, lsl #0
	bl {vg_keccak_squeeze_scratch}
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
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
	sub sp, sp, #80
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	str q31, [x9, #64]
	add sp, sp, #80
	ret
	.p2align 6

vg_mldsa87_prepare_verifying_key_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
	str x16, [sp, #8]
	bl {vg_mldsa87_prepare_verifying_key_matrix_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_prepare_signing_key_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
	str x16, [sp, #8]
	bl {vg_mldsa87_prepare_signing_key_matrix_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_prepare_verifying_key_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
	str x16, [sp, #8]
	bl {vg_mldsa87_prepare_verifying_key_matrix_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_prepare_signing_key_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
	str x16, [sp, #8]
	bl {vg_mldsa87_prepare_signing_key_matrix_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_prepare_verifying_key_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
	str x16, [sp, #8]
	bl {vg_mldsa87_prepare_verifying_key_matrix_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_prepare_signing_key_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
	str x16, [sp, #8]
	bl {vg_mldsa87_prepare_signing_key_matrix_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x5, x0, #0
	movz x6, #0, lsl #0
	bl {vg_mldsa87_sign_with_cache_sha3}
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign_prepared_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz w5, #0, lsl #0
	movk w5, #1, lsl #16
	ldr x6, [x0, #4896]
	mul x6, x6, x5
	movz x5, #4928, lsl #0
	add x5, x0, x5
	cbnz x6, 20f
	movz x0, #0, lsl #0
	b 21f
20:
	bl {vg_mldsa87_sign_with_cache_sha3}
21:
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x5, x0, #0
	movz x6, #0, lsl #0
	bl {vg_mldsa87_sign_with_cache_x2_sha3}
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign_prepared_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz w5, #0, lsl #0
	movk w5, #1, lsl #16
	ldr x6, [x0, #4896]
	mul x6, x6, x5
	movz x5, #4928, lsl #0
	add x5, x0, x5
	cbnz x6, 20f
	movz x0, #0, lsl #0
	b 21f
20:
	bl {vg_mldsa87_sign_with_cache_x2_sha3}
21:
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x5, x0, #0
	movz x6, #0, lsl #0
	bl {vg_mldsa87_sign_with_cache}
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign_prepared_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz w5, #0, lsl #0
	movk w5, #1, lsl #16
	ldr x6, [x0, #4896]
	mul x6, x6, x5
	movz x5, #4928, lsl #0
	add x5, x0, x5
	cbnz x6, 20f
	movz x0, #0, lsl #0
	b 21f
20:
	bl {vg_mldsa87_sign_with_cache}
21:
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #144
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
	add sp, sp, #144
	ret
	.p2align 6

vg_mldsa87_sign_message_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_sha3}
	add x16, x16, {vg_mldsa87_sign_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_prepared_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_prepared_matrix_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_matrix_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_x2_sha3}
	add x16, x16, {vg_mldsa87_sign_x2_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_prepared_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_prepared_matrix_x2_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_matrix_x2_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign}
	add x16, x16, {vg_mldsa87_sign}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_prepared_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_prepared_matrix}
	add x16, x16, {vg_mldsa87_sign_prepared_matrix}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_deterministic_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_sha3}
	add x16, x16, {vg_mldsa87_sign_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_prepared_deterministic_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_prepared_matrix_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_matrix_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_deterministic_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_x2_sha3}
	add x16, x16, {vg_mldsa87_sign_x2_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_prepared_deterministic_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_prepared_matrix_x2_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_matrix_x2_sha3}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_deterministic:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign}
	add x16, x16, {vg_mldsa87_sign}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_sign_message_prepared_deterministic_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x7, x6, #0
	add x6, x5, #0
	adrp x5, {VG_MLDSA_ZERO_RND}
	add x5, x5, {VG_MLDSA_ZERO_RND}
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_sign_prepared_matrix}
	add x16, x16, {vg_mldsa87_sign_prepared_matrix}
	str x16, [sp, #24]
	bl {vg_mldsa87_sign_message_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_sample_in_ball_sha3}
	add x16, x16, {vg_mldsa_sample_in_ball_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify_prepared_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_sample_in_ball_sha3}
	add x16, x16, {vg_mldsa_sample_in_ball_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_prepared_matrix_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify_prepared_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_prepared_matrix_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify_prepared_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #0]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_prepared_matrix_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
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
	ret
	.p2align 6

vg_mldsa87_verify_message_cached_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	str x30, [sp, #64]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_verify_sha3}
	add x16, x16, {vg_mldsa87_verify_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball_sha3}
	add x16, x16, {vg_mldsa_sample_in_ball_sha3}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #48]
	bl {vg_mldsa87_verify_message_core}
	ldr x30, [sp, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #336
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #336
	ret
	.p2align 6

vg_mldsa87_verify_message_prepared_matrix_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	str x30, [sp, #64]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_verify_prepared_matrix_sha3}
	add x16, x16, {vg_mldsa87_verify_prepared_matrix_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball_sha3}
	add x16, x16, {vg_mldsa_sample_in_ball_sha3}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #48]
	bl {vg_mldsa87_verify_message_core}
	ldr x30, [sp, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #336
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #336
	ret
	.p2align 6

vg_mldsa87_verify_message_cached_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	str x30, [sp, #64]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_verify_x2_sha3}
	add x16, x16, {vg_mldsa87_verify_x2_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #48]
	bl {vg_mldsa87_verify_message_core}
	ldr x30, [sp, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #336
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #336
	ret
	.p2align 6

vg_mldsa87_verify_message_prepared_matrix_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	str x30, [sp, #64]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_verify_prepared_matrix_x2_sha3}
	add x16, x16, {vg_mldsa87_verify_prepared_matrix_x2_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb_sha3}
	str x16, [sp, #48]
	bl {vg_mldsa87_verify_message_core}
	ldr x30, [sp, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #336
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #336
	ret
	.p2align 6

vg_mldsa87_verify_message_cached:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	str x30, [sp, #64]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_verify}
	add x16, x16, {vg_mldsa87_verify}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb}
	str x16, [sp, #48]
	bl {vg_mldsa87_verify_message_core}
	ldr x30, [sp, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #336
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #336
	ret
	.p2align 6

vg_mldsa87_verify_message_prepared_matrix:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	str x30, [sp, #64]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_mldsa87_verify_prepared_matrix}
	add x16, x16, {vg_mldsa87_verify_prepared_matrix}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly2_absorb}
	add x16, x16, {vg_mldsa_rej_ntt_poly2_absorb}
	str x16, [sp, #48]
	bl {vg_mldsa87_verify_message_core}
	ldr x30, [sp, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #336
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #336
	ret
	.p2align 6
