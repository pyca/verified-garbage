// The functions of `src/internal/vg_mldsa87_prepare_verifying_key_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_prepare_verifying_key_matrix_core:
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
	add x1, x27, #3648
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 20f
	add x1, x27, #3648
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
20:
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #5, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #6720, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 21f
	movz x1, #6720, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
21:
	movz x9, #6, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #9792, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 22f
	movz x1, #9792, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
22:
	movz x0, #12864, lsl #0
	add x0, x27, x0
	movz x1, #11840, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
23:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 23b
	movz x0, #11840, lsl #0
	add x0, x27, x0
	movz x1, #10816, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
24:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 24b
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #260, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #13888, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #13888, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #261, lsl #0
	movk x9, #262, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #16960, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #16960, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x0, #20032, lsl #0
	add x0, x27, x0
	movz x1, #19008, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
27:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 27b
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #21056, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #21056, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #516, lsl #0
	movk x9, #517, lsl #16
	movk x9, #518, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #24128, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #24128, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #28224, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #28224, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #773, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #31296, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #31296, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x9, #774, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #1025, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #34368, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 212f
	movz x1, #34368, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
212:
	movz x0, #37440, lsl #0
	add x0, x27, x0
	movz x1, #36416, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
213:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 213b
	movz x0, #36416, lsl #0
	add x0, x27, x0
	movz x1, #35392, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
214:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 214b
	movz x9, #1026, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1028, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #38464, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 215f
	movz x1, #38464, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	movz x9, #1029, lsl #0
	movk x9, #1030, lsl #16
	movk x9, #1280, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #41536, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 216f
	movz x1, #41536, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
216:
	movz x0, #44608, lsl #0
	add x0, x27, x0
	movz x1, #43584, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
217:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 217b
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #45632, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 218f
	movz x1, #45632, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
218:
	movz x9, #1284, lsl #0
	movk x9, #1285, lsl #16
	movk x9, #1286, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #48704, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 219f
	movz x1, #48704, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
219:
	movz x9, #1536, lsl #0
	movk x9, #1537, lsl #16
	movk x9, #1538, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #52800, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 220f
	movz x1, #52800, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
220:
	movz x9, #1539, lsl #0
	movk x9, #1540, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #55872, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 221f
	movz x1, #55872, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
221:
	movz x9, #1542, lsl #0
	movk x9, #1792, lsl #16
	movk x9, #1793, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #58944, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 222f
	movz x1, #58944, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
222:
	movz x0, #62016, lsl #0
	add x0, x27, x0
	movz x1, #60992, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
223:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 223b
	movz x0, #60992, lsl #0
	add x0, x27, x0
	movz x1, #59968, lsl #0
	add x1, x27, x1
	movz x2, #64, lsl #0
224:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 224b
	movz x9, #1794, lsl #0
	movk x9, #1795, lsl #16
	movk x9, #1796, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #63040, lsl #0
	add x1, x27, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #16]
	blr x16
	and w24, w24, w0
	cbnz w0, 225f
	movz x1, #63040, lsl #0
	add x1, x27, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
225:
	movz x9, #5, lsl #0
	strb w9, [x26, #1184]
	movz x9, #7, lsl #0
	strb w9, [x26, #1185]
	add x0, x26, #1152
	movz w1, #576, lsl #0
	movk w1, #1, lsl #16
	add x1, x27, x1
	add x2, x26, #2048
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	movz w1, #576, lsl #0
	movk w1, #1, lsl #16
	add x1, x27, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x9, #6, lsl #0
	strb w9, [x26, #1184]
	movz x9, #7, lsl #0
	strb w9, [x26, #1185]
	add x0, x26, #1152
	movz w1, #1600, lsl #0
	movk w1, #1, lsl #16
	add x1, x27, x1
	add x2, x26, #2048
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	movz w1, #1600, lsl #0
	movk w1, #1, lsl #16
	add x1, x27, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	add x0, x25, #32
	add x1, x27, #2624
	bl {vg_mldsa_unpack_t1}
	add x0, x27, #2624
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #352
	movz x1, #10816, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #10816, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #672
	movz x1, #19008, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #19008, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #992
	movz x1, #27200, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #27200, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #1312
	movz x1, #35392, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #35392, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #1632
	movz x1, #43584, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #43584, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #1952
	movz x1, #51776, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #51776, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x25, #2272
	movz x1, #59968, lsl #0
	add x1, x27, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #59968, lsl #0
	add x0, x27, x0
	add x1, x26, #2048
	bl {vg_mldsa_ntt}
	add x0, x27, #0
	add x1, x25, #0
	movz x2, #162, lsl #0
226:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 226b
	str x24, [x27, #2592]
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
