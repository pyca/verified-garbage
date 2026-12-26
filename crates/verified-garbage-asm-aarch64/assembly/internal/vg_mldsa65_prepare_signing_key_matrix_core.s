// The functions of `src/internal/vg_mldsa65_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_prepare_signing_key_matrix_core:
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
	movz x1, #5120, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 20f
	movz x1, #5120, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
20:
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #256, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #8192, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 21f
	movz x1, #8192, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
21:
	movz x0, #11264, lsl #0
	add x0, x27, x0
	movz x1, #10240, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
22:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 22b
	movz x9, #257, lsl #0
	movk x9, #258, lsl #16
	movk x9, #259, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #12288, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 23f
	movz x1, #12288, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
23:
	movz x9, #260, lsl #0
	movk x9, #512, lsl #16
	movk x9, #513, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #15360, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 24f
	movz x1, #15360, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
24:
	movz x0, #18432, lsl #0
	add x0, x27, x0
	movz x1, #17408, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
25:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 25b
	movz x0, #17408, lsl #0
	add x0, x27, x0
	movz x1, #16384, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
26:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 26b
	movz x9, #514, lsl #0
	movk x9, #515, lsl #16
	movk x9, #516, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #19456, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #19456, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #23552, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #23552, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #1024, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #26624, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #26624, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x0, #29696, lsl #0
	add x0, x27, x0
	movz x1, #28672, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
210:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 210b
	movz x9, #1025, lsl #0
	movk x9, #1026, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #30720, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #30720, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x9, #1028, lsl #0
	movk x9, #1280, lsl #16
	movk x9, #1281, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #33792, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 212f
	movz x1, #33792, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
212:
	movz x0, #36864, lsl #0
	add x0, x27, x0
	movz x1, #35840, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
213:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 213b
	movz x0, #35840, lsl #0
	add x0, x27, x0
	movz x1, #34816, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
214:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 214b
	movz x9, #1282, lsl #0
	movk x9, #1283, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #37888, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 215f
	movz x1, #37888, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	add x0, x25, #1536
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #4096, lsl #0
	add x4, x27, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #4096, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #1952
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #10240, lsl #0
	add x4, x27, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #10240, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #2368
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #16384, lsl #0
	add x4, x27, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #16384, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #2784
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #22528, lsl #0
	add x4, x27, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #22528, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #3200
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #28672, lsl #0
	add x4, x27, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #28672, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #3616
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #34816, lsl #0
	add x4, x27, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #34816, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x27, #0
	add x1, x25, #0
	movz x2, #252, lsl #0
216:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 216b
	str x24, [x27, #4032]
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
