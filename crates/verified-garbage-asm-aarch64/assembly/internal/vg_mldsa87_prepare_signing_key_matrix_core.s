// The functions of `src/internal/vg_mldsa87_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_prepare_signing_key_matrix_core:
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
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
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
	movk x9, #4, lsl #16
	movk x9, #5, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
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
	movz x9, #6, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #10240, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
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
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #260, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #13312, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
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
	movz x9, #261, lsl #0
	movk x9, #262, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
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
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #516, lsl #0
	movk x9, #517, lsl #16
	movk x9, #518, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #25600, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #25600, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #773, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #28672, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #28672, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #774, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #1025, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #31744, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #31744, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #1026, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1028, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #34816, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #34816, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #1029, lsl #0
	movk x9, #1030, lsl #16
	movk x9, #1280, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #37888, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #37888, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #40960, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 212f
	movz x1, #40960, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
212:
	movz x9, #1284, lsl #0
	movk x9, #1285, lsl #16
	movk x9, #1286, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #44032, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 213f
	movz x1, #44032, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
213:
	movz x9, #1536, lsl #0
	movk x9, #1537, lsl #16
	movk x9, #1538, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #47104, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 214f
	movz x1, #47104, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
214:
	movz x9, #1539, lsl #0
	movk x9, #1540, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #50176, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 215f
	movz x1, #50176, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	movz x9, #1542, lsl #0
	movk x9, #1792, lsl #16
	movk x9, #1793, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #53248, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 216f
	movz x1, #53248, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
216:
	movz x9, #1794, lsl #0
	movk x9, #1795, lsl #16
	movk x9, #1796, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #56320, lsl #0
	add x1, x26, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 217f
	movz x1, #56320, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
217:
	movz x9, #5, lsl #0
	strb w9, [x26, #1184]
	movz x9, #7, lsl #0
	strb w9, [x26, #1185]
	add x0, x26, #1152
	movz x1, #59392, lsl #0
	add x1, x26, x1
	add x2, x26, #2048
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	movz x1, #59392, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x9, #6, lsl #0
	strb w9, [x26, #1184]
	movz x9, #7, lsl #0
	strb w9, [x26, #1185]
	add x0, x26, #1152
	movz x1, #60416, lsl #0
	add x1, x26, x1
	add x2, x26, #2048
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	movz x1, #60416, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	add x0, x25, #1568
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	add x4, x26, #3072
	bl {vg_mldsa_bit_unpack}
	add x0, x26, #3072
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #4928, lsl #0
	add x0, x27, x0
	add x1, x26, #3072
	movz x2, #512, lsl #0
218:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 218b
	add x0, x25, #1984
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #10240, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #10240, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #13120, lsl #0
	add x0, x27, x0
	movz x1, #10240, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
219:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 219b
	add x0, x25, #2400
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #17408, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #17408, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #21312, lsl #0
	add x0, x27, x0
	movz x1, #17408, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
220:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 220b
	add x0, x25, #2816
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #24576, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #24576, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #29504, lsl #0
	add x0, x27, x0
	movz x1, #24576, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
221:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 221b
	add x0, x25, #3232
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #31744, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #31744, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #37696, lsl #0
	add x0, x27, x0
	movz x1, #31744, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
222:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 222b
	add x0, x25, #3648
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #38912, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #38912, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #45888, lsl #0
	add x0, x27, x0
	movz x1, #38912, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
223:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 223b
	add x0, x25, #4064
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #46080, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #46080, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #54080, lsl #0
	add x0, x27, x0
	movz x1, #46080, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
224:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 224b
	movz x0, #4480, lsl #0
	add x0, x25, x0
	movz x1, #416, lsl #0
	movz x2, #4095, lsl #0
	movz x3, #4096, lsl #0
	movz x4, #53248, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #53248, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	movz x0, #62272, lsl #0
	add x0, x27, x0
	movz x1, #53248, lsl #0
	add x1, x26, x1
	movz x2, #512, lsl #0
225:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 225b
	add x0, x27, #0
	add x1, x25, #0
	movz x2, #306, lsl #0
226:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 226b
	str x24, [x27, #4896]
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
