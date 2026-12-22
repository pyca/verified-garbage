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
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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

vg_mldsa87_prepare_verifying_key:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #16
	ldr xzr, [sp]
	str x25, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x26, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x27, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x30, [sp, #0]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x0, x26, #0
	add x1, x25, #0
	movz x2, #162, lsl #0
20:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 20b
	add x0, x25, #32
	add x1, x26, #2592
	bl {vg_mldsa_unpack_t1}
	add x0, x26, #2592
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #352
	add x1, x26, #3616
	bl {vg_mldsa_unpack_t1}
	add x0, x26, #3616
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #672
	movz x1, #4640, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #4640, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #992
	movz x1, #5664, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #5664, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1312
	movz x1, #6688, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #6688, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1632
	movz x1, #7712, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #7712, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1952
	movz x1, #8736, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #8736, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #2272
	movz x1, #9760, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #9760, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	ldr x30, [sp, #0]
	add sp, sp, #16
	ldr x27, [sp, #0]
	add sp, sp, #16
	ldr x26, [sp, #0]
	add sp, sp, #16
	ldr x25, [sp, #0]
	add sp, sp, #16
	ldp x29, x30, [sp], #16
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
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
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #96
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	stp q31, q31, [x9, #64]
	add sp, sp, #96
	ret
	.p2align 6

vg_mldsa87_prepare_signing_key:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #16
	ldr xzr, [sp]
	str x25, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x26, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x27, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x30, [sp, #0]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x0, x26, #0
	add x1, x25, #0
	movz x2, #306, lsl #0
20:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 20b
	add x0, x25, #128
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #4896, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #4896, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #224
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #5920, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #5920, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #320
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #6944, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #6944, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #416
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #7968, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #7968, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #512
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #8992, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #8992, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #608
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #10016, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #10016, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #704
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #11040, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #11040, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #800
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #12064, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #12064, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #896
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #13088, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #13088, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #992
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #14112, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #14112, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1088
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #15136, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #15136, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1184
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #16160, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #16160, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1280
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #17184, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #17184, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1376
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #18208, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #18208, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1472
	movz x1, #96, lsl #0
	movz x2, #2, lsl #0
	movz x3, #2, lsl #0
	movz x4, #19232, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #19232, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1568
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #20256, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #20256, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #1984
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #21280, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #21280, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #2400
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #22304, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #22304, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #2816
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #23328, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #23328, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #3232
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #24352, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #24352, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #3648
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #25376, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #25376, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	add x0, x25, #4064
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #26400, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #26400, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	movz x0, #4480, lsl #0
	add x0, x25, x0
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #27424, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #27424, lsl #0
	add x0, x26, x0
	add x1, x27, #0
	bl {vg_mldsa_ntt}
	ldr x30, [sp, #0]
	add sp, sp, #16
	ldr x27, [sp, #0]
	add sp, sp, #16
	ldr x26, [sp, #0]
	add sp, sp, #16
	ldr x25, [sp, #0]
	add sp, sp, #16
	ldp x29, x30, [sp], #16
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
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
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #96
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	stp q31, q31, [x9, #64]
	add sp, sp, #96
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

vg_mldsa87_sign_prepared_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x5, #4896, lsl #0
	add x5, x0, x5
	movz x6, #23552, lsl #0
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

vg_mldsa87_sign_prepared_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x5, #4896, lsl #0
	add x5, x0, x5
	movz x6, #23552, lsl #0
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

vg_mldsa87_sign_prepared:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x5, #4896, lsl #0
	add x5, x0, x5
	movz x6, #23552, lsl #0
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

vg_mldsa87_sign_message_prepared_sha3:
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
	adrp x16, {vg_mldsa87_sign_prepared_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_sha3}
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

vg_mldsa87_sign_message_prepared_x2_sha3:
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
	adrp x16, {vg_mldsa87_sign_prepared_x2_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_x2_sha3}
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

vg_mldsa87_sign_message_prepared:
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
	adrp x16, {vg_mldsa87_sign_prepared}
	add x16, x16, {vg_mldsa87_sign_prepared}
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

vg_mldsa87_sign_message_prepared_deterministic_sha3:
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
	adrp x16, {vg_mldsa87_sign_prepared_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_sha3}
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

vg_mldsa87_sign_message_prepared_deterministic_x2_sha3:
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
	adrp x16, {vg_mldsa87_sign_prepared_x2_sha3}
	add x16, x16, {vg_mldsa87_sign_prepared_x2_sha3}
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

vg_mldsa87_sign_message_prepared_deterministic:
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
	adrp x16, {vg_mldsa87_sign_prepared}
	add x16, x16, {vg_mldsa87_sign_prepared}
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
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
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

vg_mldsa87_verify_prepared_sha3:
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
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_prepared_core}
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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

vg_mldsa87_verify_prepared_x2_sha3:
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_prepared_core}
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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

vg_mldsa87_verify_prepared:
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
	str x16, [sp, #40]
	bl {vg_mldsa87_verify_prepared_core}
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
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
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

vg_mldsa87_verify_message_prepared_sha3:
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
	adrp x16, {vg_mldsa87_verify_prepared_sha3}
	add x16, x16, {vg_mldsa87_verify_prepared_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball_sha3}
	add x16, x16, {vg_mldsa_sample_in_ball_sha3}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly_sha3}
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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

vg_mldsa87_verify_message_prepared_x2_sha3:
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
	adrp x16, {vg_mldsa87_verify_prepared_x2_sha3}
	add x16, x16, {vg_mldsa87_verify_prepared_x2_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3_sha3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3_sha3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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

vg_mldsa87_verify_message_prepared:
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
	adrp x16, {vg_mldsa87_verify_prepared}
	add x16, x16, {vg_mldsa87_verify_prepared}
	str x16, [sp, #24]
	adrp x16, {vg_mldsa_sample_in_ball}
	add x16, x16, {vg_mldsa_sample_in_ball}
	str x16, [sp, #32]
	adrp x16, {vg_mldsa_rej_ntt_poly3}
	add x16, x16, {vg_mldsa_rej_ntt_poly3}
	str x16, [sp, #40]
	adrp x16, {vg_mldsa_rej_ntt_poly}
	add x16, x16, {vg_mldsa_rej_ntt_poly}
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
