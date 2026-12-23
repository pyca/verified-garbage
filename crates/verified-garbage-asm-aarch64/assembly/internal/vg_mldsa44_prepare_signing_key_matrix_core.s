// The functions of `src/internal/vg_mldsa44_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_prepare_signing_key_matrix_core:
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
	ldr x9, [x25, #0]
	str x9, [x26, #1152]
	ldr x9, [x25, #8]
	str x9, [x26, #1160]
	ldr x9, [x25, #16]
	str x9, [x26, #1168]
	ldr x9, [x25, #24]
	str x9, [x26, #1176]
	add x10, x26, #1408
	ldr x9, [x26, #1152]
	str x9, [x10, #0]
	ldr x9, [x26, #1160]
	str x9, [x10, #8]
	ldr x9, [x26, #1168]
	str x9, [x10, #16]
	ldr x9, [x26, #1176]
	str x9, [x10, #24]
	add x10, x26, #1442
	ldr x9, [x26, #1152]
	str x9, [x10, #0]
	ldr x9, [x26, #1160]
	str x9, [x10, #8]
	ldr x9, [x26, #1168]
	str x9, [x10, #16]
	ldr x9, [x26, #1176]
	str x9, [x10, #24]
	add x10, x26, #1476
	ldr x9, [x26, #1152]
	str x9, [x10, #0]
	ldr x9, [x26, #1160]
	str x9, [x10, #8]
	ldr x9, [x26, #1168]
	str x9, [x10, #16]
	ldr x9, [x26, #1176]
	str x9, [x10, #24]
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	movk x9, #2, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #4096, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 20f
	movz x1, #4096, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
20:
	movz x9, #3, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 21f
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
21:
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #10240, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 22f
	movz x1, #10240, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
22:
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #13312, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 23f
	movz x1, #13312, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
23:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 24f
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
24:
	movz x9, #3, lsl #0
	strb w9, [x26, #1184]
	movz x9, #3, lsl #0
	strb w9, [x26, #1185]
	add x0, x26, #1152
	movz x1, #19456, lsl #0
	add x1, x26, x1
	add x2, x26, #2048
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	add x0, x25, #896
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	add x4, x26, #3072
	bl {vg_mldsa_bit_unpack}
	add x0, x26, #3072
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x27, #2624
	add x1, x26, #3072
	movz x2, #320, lsl #0
25:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 25b
	add x0, x25, #1312
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #7168, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #7168, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #7744, lsl #0
	add x0, x27, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #320, lsl #0
26:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 26b
	add x0, x25, #1728
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #11264, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #11264, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #12864, lsl #0
	add x0, x27, x0
	movz x1, #11264, lsl #0
	add x1, x26, x1
	movz x2, #320, lsl #0
27:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 27b
	add x0, x25, #2144
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #15360, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #17984, lsl #0
	add x0, x27, x0
	movz x1, #15360, lsl #0
	add x1, x26, x1
	movz x2, #320, lsl #0
28:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 28b
	add x0, x27, #0
	add x1, x25, #0
	movz x2, #160, lsl #0
29:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 29b
	str x24, [x27, #2560]
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
