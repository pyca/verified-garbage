// The functions of `src/internal/vg_mldsa87_verify_with_cache_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_with_cache_sha3:
	str x21, [sp, #-16]!
	str x22, [sp, #-16]!
	add x21, x4, #0
	add x22, x5, #0
	str x24, [x3, #840]
	str x25, [x3, #848]
	str x26, [x3, #856]
	str x27, [x3, #864]
	str x28, [x3, #872]
	str x30, [x3, #880]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x28, x3, #0
	movz x24, #1, lsl #0
	movz x0, #4544, lsl #0
	add x0, x27, x0
	movz x1, #83, lsl #0
	movz x2, #75, lsl #0
	movz x3, #62464, lsl #0
	add x3, x28, x3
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
	movz w4, #5120, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #5120, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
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
	movz w4, #6144, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #6144, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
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
	movz w4, #7168, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #7168, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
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
	movz w4, #8192, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #8192, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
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
	movz w4, #9216, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #9216, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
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
	movz w4, #10240, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #10240, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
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
	movz w4, #11264, lsl #0
	movk w4, #1, lsl #16
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #65416, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	cbnz x24, 22f
	b 23f
22:
	ldr x9, [x25, #0]
	str x9, [x28, #1152]
	ldr x9, [x25, #8]
	str x9, [x28, #1160]
	ldr x9, [x25, #16]
	str x9, [x28, #1168]
	ldr x9, [x25, #24]
	str x9, [x28, #1176]
	add x10, x28, #1408
	ldr x9, [x28, #1152]
	str x9, [x10, #0]
	ldr x9, [x28, #1160]
	str x9, [x10, #8]
	ldr x9, [x28, #1168]
	str x9, [x10, #16]
	ldr x9, [x28, #1176]
	str x9, [x10, #24]
	add x10, x28, #1442
	ldr x9, [x28, #1152]
	str x9, [x10, #0]
	ldr x9, [x28, #1160]
	str x9, [x10, #8]
	ldr x9, [x28, #1168]
	str x9, [x10, #16]
	ldr x9, [x28, #1176]
	str x9, [x10, #24]
	add x10, x28, #1476
	ldr x9, [x28, #1152]
	str x9, [x10, #0]
	ldr x9, [x28, #1160]
	str x9, [x10, #8]
	ldr x9, [x28, #1168]
	str x9, [x10, #16]
	ldr x9, [x28, #1176]
	str x9, [x10, #24]
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	movk x9, #2, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 24f
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
24:
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #5, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #7168, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #7168, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #6, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #10240, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #10240, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #260, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #13312, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #13312, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #261, lsl #0
	movk x9, #262, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #16384, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #16384, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #516, lsl #0
	movk x9, #517, lsl #16
	movk x9, #518, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #22528, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #22528, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #773, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #28672, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 212f
	movz x1, #28672, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
212:
	movz x9, #774, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #1025, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #31744, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 213f
	movz x1, #31744, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
213:
	movz x9, #1026, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1028, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #34816, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 214f
	movz x1, #34816, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
214:
	movz x9, #1029, lsl #0
	movk x9, #1030, lsl #16
	movk x9, #1280, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #37888, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 215f
	movz x1, #37888, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #40960, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 216f
	movz x1, #40960, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
216:
	movz x9, #1284, lsl #0
	movk x9, #1285, lsl #16
	movk x9, #1286, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #44032, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 217f
	movz x1, #44032, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
217:
	movz x9, #1536, lsl #0
	movk x9, #1537, lsl #16
	movk x9, #1538, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 218f
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
218:
	movz x9, #1539, lsl #0
	movk x9, #1540, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #50176, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 219f
	movz x1, #50176, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
219:
	movz x9, #1542, lsl #0
	movk x9, #1792, lsl #16
	movk x9, #1793, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #53248, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 220f
	movz x1, #53248, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
220:
	movz x9, #1794, lsl #0
	movk x9, #1795, lsl #16
	movk x9, #1796, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #56320, lsl #0
	add x1, x28, x1
	movz w2, #12288, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 221f
	movz x1, #56320, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
221:
	movz x9, #5, lsl #0
	strb w9, [x28, #1184]
	movz x9, #7, lsl #0
	strb w9, [x28, #1185]
	add x0, x28, #1152
	movz x1, #59392, lsl #0
	add x1, x28, x1
	add x2, x28, #2048
	bl {vg_mldsa_rej_ntt_poly_sha3}
	and w24, w24, w0
	movz x1, #59392, lsl #0
	add x1, x28, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x9, #6, lsl #0
	strb w9, [x28, #1184]
	movz x9, #7, lsl #0
	strb w9, [x28, #1185]
	add x0, x28, #1152
	movz x1, #60416, lsl #0
	add x1, x28, x1
	add x2, x28, #2048
	bl {vg_mldsa_rej_ntt_poly_sha3}
	and w24, w24, w0
	movz x1, #60416, lsl #0
	add x1, x28, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	add x0, x27, #0
	movz x1, #64, lsl #0
	movz x2, #60, lsl #0
	movz w3, #12288, lsl #0
	movk w3, #1, lsl #16
	add x3, x28, x3
	add x4, x28, #2048
	bl {vg_mldsa_sample_in_ball_sha3}
	and w24, w24, w0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz w0, #5120, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #6144, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #7168, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #8192, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #9216, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #10240, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 222f
	add x0, x25, #32
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 223f
222:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	add x1, x21, #0
	movz x2, #64, lsl #0
224:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 224b
223:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #61440, lsl #0
	add x0, x28, x0
	movz x1, #62464, lsl #0
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #11264, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 225f
	add x0, x25, #352
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 226f
225:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	add x1, x21, #1024
	movz x2, #64, lsl #0
227:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 227b
226:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #61568, lsl #0
	add x0, x28, x0
	movz x1, #63488, lsl #0
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #18432, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 228f
	add x0, x25, #672
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 229f
228:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	add x1, x21, #2048
	movz x2, #64, lsl #0
230:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 230b
229:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #61696, lsl #0
	add x0, x28, x0
	movz x1, #64512, lsl #0
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 231f
	add x0, x25, #992
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 232f
231:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	add x1, x21, #3072
	movz x2, #64, lsl #0
233:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 233b
232:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #61824, lsl #0
	add x0, x28, x0
	movz w1, #0, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #32768, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 234f
	add x0, x25, #1312
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 235f
234:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4096, lsl #0
	add x1, x21, x1
	movz x2, #64, lsl #0
236:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 236b
235:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #61952, lsl #0
	add x0, x28, x0
	movz w1, #1024, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #39936, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 237f
	add x0, x25, #1632
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 238f
237:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #5120, lsl #0
	add x1, x21, x1
	movz x2, #64, lsl #0
239:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 239b
238:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #62080, lsl #0
	add x0, x28, x0
	movz w1, #2048, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 240f
	add x0, x25, #1952
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 241f
240:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #6144, lsl #0
	add x1, x21, x1
	movz x2, #64, lsl #0
242:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 242b
241:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #62208, lsl #0
	add x0, x28, x0
	movz w1, #3072, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #54272, lsl #0
	add x1, x28, x1
	movz w2, #5120, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot7}
	cbnz x22, 243f
	add x0, x25, #2272
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 244f
243:
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #7168, lsl #0
	add x1, x21, x1
	movz x2, #64, lsl #0
245:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 245b
244:
	movz w0, #14336, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz w0, #15360, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #62336, lsl #0
	add x0, x28, x0
	movz w1, #4096, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #15360, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	add x0, x28, #0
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
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x26, #0
	movz x4, #64, lsl #0
	bl {vg_keccak_absorb_scratch_sha3}
	add x2, x0, #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	movz x3, #61440, lsl #0
	add x3, x28, x3
	movz x4, #1024, lsl #0
	bl {vg_keccak_absorb_scratch_sha3}
	add x2, x0, #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x4, x28, #200
	movz x3, #31, lsl #0
	bl {vg_keccak_pad_scratch_sha3}
	movz x2, #0, lsl #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x28, #1024
	movz x4, #64, lsl #0
	bl {vg_keccak_squeeze_scratch_sha3}
	add x0, x28, #1024
	add x1, x27, #0
	movz x2, #64, lsl #0
	movz x10, #0, lsl #0
246:
	ldrb w9, [x0, #0]
	ldrb w11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #1
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 246b
	sub x10, x10, #1
	lsr x10, x10, #63
	and w24, w24, w10
23:
21:
	add x0, x24, #0
	ldr x30, [x28, #880]
	ldr x24, [x28, #840]
	ldr x25, [x28, #848]
	ldr x26, [x28, #856]
	ldr x27, [x28, #864]
	ldr x28, [x28, #872]
	ldr x22, [sp], #16
	ldr x21, [sp], #16
	ret
	.p2align 6
