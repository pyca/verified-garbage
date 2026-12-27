// The functions of `src/internal/vg_mldsa87_verify_with_cache.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_with_cache:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #16
	ldr xzr, [sp]
	str x21, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x22, [sp, #0]
	add x21, x4, #0
	add x22, x5, #0
	ldr x9, [x1, #0]
	str x9, [x3, #896]
	ldr x9, [x1, #8]
	str x9, [x3, #904]
	ldr x9, [x1, #16]
	str x9, [x3, #912]
	ldr x9, [x1, #24]
	str x9, [x3, #920]
	ldr x9, [x1, #32]
	str x9, [x3, #928]
	ldr x9, [x1, #40]
	str x9, [x3, #936]
	ldr x9, [x1, #48]
	str x9, [x3, #944]
	ldr x9, [x1, #56]
	str x9, [x3, #952]
	str x24, [x3, #840]
	str x25, [x3, #848]
	str x26, [x3, #856]
	str x27, [x3, #864]
	str x30, [x3, #872]
	add x25, x0, #0
	add x27, x2, #0
	add x26, x3, #0
	movz x24, #1, lsl #0
	movz x0, #4544, lsl #0
	add x0, x27, x0
	movz x1, #83, lsl #0
	movz x2, #75, lsl #0
	movz x3, #5120, lsl #0
	add x3, x26, x3
	movz x4, #2048, lsl #0
	bl {vg_mldsa_hint_bit_unpack}
	and w24, w24, w0
	cbnz x24, 20f
	b 21f
20:
	add x0, x27, #64
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #14336, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #704
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #15360, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #1344
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #16384, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #16384, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #1984
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #17408, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #17408, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #2624
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #18432, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #18432, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #3264
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #19456, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #3904
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #20480, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	cbnz x24, 22f
	b 23f
22:
	add x0, x27, #0
	movz x1, #64, lsl #0
	movz x2, #60, lsl #0
	movz x3, #22528, lsl #0
	add x3, x26, x3
	add x4, x26, #2048
	ldr x16, [sp, #64]
	blr x16
	and w24, w24, w0
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x0, #14336, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #16384, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #17408, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #18432, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #0, lsl #0
	movz x1, #13312, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x0, #13312, lsl #0
	add x0, x26, x0
	movz x1, #22528, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_sub}
	movz x0, #13312, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	cbnz x22, 24f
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
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #5, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x9, #6, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #260, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #32768, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #32768, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #261, lsl #0
	movk x9, #262, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #35840, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #35840, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #38912, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #38912, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #516, lsl #0
	movk x9, #517, lsl #16
	movk x9, #518, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #41984, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #41984, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
24:
	cbnz x22, 212f
	add x0, x25, #32
	movz x1, #22528, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 213f
212:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	add x1, x21, #0
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
213:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4096, lsl #0
	add x0, x26, x0
	movz x1, #5120, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 214f
	add x0, x25, #352
	movz x1, #29696, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #29696, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 215f
214:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #8192, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
215:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4224, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 216f
	add x0, x25, #672
	movz x1, #36864, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #36864, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #36864, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 217f
216:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #16384, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
217:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4352, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 218f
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
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 219f
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
219:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #773, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 220f
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
220:
	movz x9, #774, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #1025, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 221f
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
221:
	movz x9, #1026, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1028, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #32768, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 222f
	movz x1, #32768, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
222:
	movz x9, #1029, lsl #0
	movk x9, #1030, lsl #16
	movk x9, #1280, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #35840, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 223f
	movz x1, #35840, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
223:
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #38912, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 224f
	movz x1, #38912, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
224:
	movz x9, #1284, lsl #0
	movk x9, #1285, lsl #16
	movk x9, #1286, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #41984, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 225f
	movz x1, #41984, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
225:
218:
	cbnz x22, 226f
	add x0, x25, #992
	movz x1, #22528, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 227f
226:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #24576, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
227:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4480, lsl #0
	add x0, x26, x0
	movz x1, #8192, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 228f
	add x0, x25, #1312
	movz x1, #29696, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #29696, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 229f
228:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #32768, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
229:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4608, lsl #0
	add x0, x26, x0
	movz x1, #9216, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 230f
	add x0, x25, #1632
	movz x1, #36864, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #36864, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #36864, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 231f
230:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #40960, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
231:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4736, lsl #0
	add x0, x26, x0
	movz x1, #10240, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 232f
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
	movz x9, #1536, lsl #0
	movk x9, #1537, lsl #16
	movk x9, #1538, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 233f
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
233:
	movz x9, #1539, lsl #0
	movk x9, #1540, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 234f
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
234:
	movz x9, #1542, lsl #0
	movk x9, #1792, lsl #16
	movk x9, #1793, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 235f
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
235:
	movz x9, #1794, lsl #0
	movk x9, #1795, lsl #16
	movk x9, #1796, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #32768, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 236f
	movz x1, #32768, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
236:
232:
	cbnz x22, 237f
	add x0, x25, #1952
	movz x1, #22528, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 238f
237:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #49152, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
238:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4864, lsl #0
	add x0, x26, x0
	movz x1, #11264, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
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
	add x3, x26, #896
	movz x4, #64, lsl #0
	ldr x16, [sp, #80]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	movz x3, #4096, lsl #0
	add x3, x26, x3
	movz x4, #72, lsl #0
	ldr x16, [sp, #80]
	blr x16
	cbnz x22, 239f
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
	movz x9, #1797, lsl #0
	movk x9, #1798, lsl #16
	movk x9, #2048, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x9, x26, #0
	movz x10, #49072, lsl #0
	add x10, x26, x10
	ldp x6, x7, [x9, #0]
	stp x6, x7, [x10, #0]
	ldp x6, x7, [x9, #16]
	stp x6, x7, [x10, #16]
	ldp x6, x7, [x9, #32]
	stp x6, x7, [x10, #32]
	ldp x6, x7, [x9, #48]
	stp x6, x7, [x10, #48]
	ldp x6, x7, [x9, #64]
	stp x6, x7, [x10, #64]
	ldp x6, x7, [x9, #80]
	stp x6, x7, [x10, #80]
	ldp x6, x7, [x9, #96]
	stp x6, x7, [x10, #96]
	ldp x6, x7, [x9, #112]
	stp x6, x7, [x10, #112]
	ldp x6, x7, [x9, #128]
	stp x6, x7, [x10, #128]
	ldp x6, x7, [x9, #144]
	stp x6, x7, [x10, #144]
	ldp x6, x7, [x9, #160]
	stp x6, x7, [x10, #160]
	ldp x6, x7, [x9, #176]
	stp x6, x7, [x10, #176]
	ldr x6, [x9, #192]
	str x6, [x10, #192]
	add x0, x26, #1408
	movz x1, #35840, lsl #0
	add x1, x26, x1
	movz x2, #45056, lsl #0
	add x2, x26, x2
	movz x3, #4168, lsl #0
	add x3, x26, x3
	movz x4, #5, lsl #0
	ldr x16, [sp, #104]
	blr x16
	and w24, w24, w0
	cbnz w0, 241f
	movz x1, #35840, lsl #0
	add x1, x26, x1
	movz x2, #32, lsl #0
	bl {vg_mldsa_mask_polys}
241:
	movz x9, #49072, lsl #0
	add x9, x26, x9
	add x10, x26, #0
	ldp x6, x7, [x9, #0]
	stp x6, x7, [x10, #0]
	ldp x6, x7, [x9, #16]
	stp x6, x7, [x10, #16]
	ldp x6, x7, [x9, #32]
	stp x6, x7, [x10, #32]
	ldp x6, x7, [x9, #48]
	stp x6, x7, [x10, #48]
	ldp x6, x7, [x9, #64]
	stp x6, x7, [x10, #64]
	ldp x6, x7, [x9, #80]
	stp x6, x7, [x10, #80]
	ldp x6, x7, [x9, #96]
	stp x6, x7, [x10, #96]
	ldp x6, x7, [x9, #112]
	stp x6, x7, [x10, #112]
	ldp x6, x7, [x9, #128]
	stp x6, x7, [x10, #128]
	ldp x6, x7, [x9, #144]
	stp x6, x7, [x10, #144]
	ldp x6, x7, [x9, #160]
	stp x6, x7, [x10, #160]
	ldp x6, x7, [x9, #176]
	stp x6, x7, [x10, #176]
	ldr x6, [x9, #192]
	str x6, [x10, #192]
	b 240f
239:
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	movz x3, #4168, lsl #0
	add x3, x26, x3
	movz x4, #680, lsl #0
	ldr x16, [sp, #80]
	blr x16
240:
	cbnz x22, 242f
	add x0, x25, #2272
	movz x1, #29696, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #29696, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #29696, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
	b 243f
242:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #57344, lsl #0
	add x1, x21, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot8}
243:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4992, lsl #0
	add x0, x26, x0
	movz x1, #12288, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	movz x3, #4848, lsl #0
	add x3, x26, x3
	movz x4, #272, lsl #0
	ldr x16, [sp, #80]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x4, x26, #200
	movz x3, #31, lsl #0
	ldr x16, [sp, #88]
	blr x16
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #1024
	movz x4, #64, lsl #0
	ldr x16, [sp, #96]
	blr x16
	add x0, x26, #1024
	add x1, x27, #0
	movz x2, #64, lsl #0
	movz x10, #0, lsl #0
244:
	ldrb w9, [x0, #0]
	ldrb w11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #1
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 244b
	sub x10, x10, #1
	lsr x10, x10, #63
	and w24, w24, w10
23:
21:
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldr x22, [sp, #0]
	add sp, sp, #16
	ldr x21, [sp, #0]
	add sp, sp, #16
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
