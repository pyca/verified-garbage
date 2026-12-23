// The functions of `src/internal/vg_mlkem1024_enc_rest_9.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_enc_rest_9:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x30, [x27, #30440]
	str x24, [x27, #30448]
	str x19, [x27, #30456]
	add x19, x0, #0
	add x24, x1, #0
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #20632, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #20632, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #25920, lsl #0
	add x0, x27, x0
	movz x1, #21656, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #21656, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #26088, lsl #0
	add x0, x27, x0
	movz x1, #22680, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #22680, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #26256, lsl #0
	add x0, x27, x0
	movz x1, #23704, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #23704, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #26424, lsl #0
	add x0, x27, x0
	movz x1, #45056, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #26592, lsl #0
	add x0, x27, x0
	movz x1, #46080, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #26760, lsl #0
	add x0, x27, x0
	movz x1, #47104, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #26928, lsl #0
	add x0, x27, x0
	movz x1, #48128, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #27096, lsl #0
	add x0, x27, x0
	movz x1, #24728, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x13, #4248, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #45056, lsl #0
	add x1, x27, x1
	add x2, x24, #0
	bl {vg_mlkem_add_compress11}
	movz x13, #5272, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #46080, lsl #0
	add x1, x27, x1
	add x2, x24, #352
	bl {vg_mlkem_add_compress11}
	movz x13, #6296, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #47104, lsl #0
	add x1, x27, x1
	add x2, x24, #704
	bl {vg_mlkem_add_compress11}
	movz x13, #7320, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_4096_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #48128, lsl #0
	add x1, x27, x1
	add x2, x24, #1056
	bl {vg_mlkem_add_compress11}
	add x0, x19, #0
	movz x1, #4248, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	add x0, x19, #384
	movz x1, #5272, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	add x0, x19, #768
	movz x1, #6296, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	add x0, x19, #1152
	movz x1, #7320, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	movz x13, #4248, lsl #0
	add x13, x27, x13
	movz x14, #20632, lsl #0
	add x14, x27, x14
	movz x15, #25752, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_1024_1024}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #24728, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 20b
	add x0, x27, #912
	movz x1, #24728, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decompress1}
	movz x0, #25752, lsl #0
	add x0, x27, x0
	movz x1, #24728, lsl #0
	add x1, x27, x1
	add x2, x24, #1408
	bl {vg_mlkem_add_compress5}
	ldr x30, [x27, #30440]
	ldr x24, [x27, #30448]
	ldr x19, [x27, #30456]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
