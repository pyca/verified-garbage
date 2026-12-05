// The functions of `src/internal/vg_mldsa65_verify_with_cache_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_verify_with_cache_sha3:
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
	add x0, x27, #3248
	movz x1, #61, lsl #0
	movz x2, #55, lsl #0
	movz x3, #35840, lsl #0
	add x3, x28, x3
	movz x4, #1536, lsl #0
	bl {vg_mldsa_hint_bit_unpack}
	and w24, w24, w0
	cbnz x24, 20f
	b 21f
20:
	add x0, x27, #48
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #41984, lsl #0
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #41984, lsl #0
	add x0, x28, x0
	movz w1, #65340, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #688
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #43008, lsl #0
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #43008, lsl #0
	add x0, x28, x0
	movz w1, #65340, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #1328
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #44032, lsl #0
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #44032, lsl #0
	add x0, x28, x0
	movz w1, #65340, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #1968
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #45056, lsl #0
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #45056, lsl #0
	add x0, x28, x0
	movz w1, #65340, lsl #0
	movk w1, #7, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #2608
	movz x1, #640, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #7, lsl #16
	movz w3, #0, lsl #0
	movk w3, #8, lsl #16
	movz x4, #46080, lsl #0
	add x4, x28, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #46080, lsl #0
	add x0, x28, x0
	movz w1, #65340, lsl #0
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
	movz x2, #47104, lsl #0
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
	movk x9, #256, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #7168, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #7168, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #257, lsl #0
	movk x9, #258, lsl #16
	movk x9, #259, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #10240, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #10240, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x9, #260, lsl #0
	movk x9, #512, lsl #16
	movk x9, #513, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #13312, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #13312, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #514, lsl #0
	movk x9, #515, lsl #16
	movk x9, #516, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #16384, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #16384, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #1024, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #22528, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #22528, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #1025, lsl #0
	movk x9, #1026, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x9, #1028, lsl #0
	movk x9, #1280, lsl #16
	movk x9, #1281, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #28672, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 212f
	movz x1, #28672, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
212:
	movz x9, #1282, lsl #0
	movk x9, #1283, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #31744, lsl #0
	add x1, x28, x1
	movz x2, #47104, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	cbnz w0, 213f
	movz x1, #31744, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
213:
	add x0, x27, #0
	movz x1, #48, lsl #0
	movz x2, #49, lsl #0
	movz x3, #47104, lsl #0
	add x3, x28, x3
	add x4, x28, #2048
	bl {vg_mldsa_sample_in_ball_sha3}
	and w24, w24, w0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x0, #41984, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #43008, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #44032, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #45056, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #46080, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #47104, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz x2, #41984, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot5}
	cbnz x22, 214f
	add x0, x25, #32
	movz x1, #48128, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #48128, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 215f
214:
	movz x0, #48128, lsl #0
	add x0, x28, x0
	add x1, x21, #0
	movz x2, #64, lsl #0
216:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 216b
215:
	movz x0, #49152, lsl #0
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48128, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #49152, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #34816, lsl #0
	add x0, x28, x0
	movz x1, #35840, lsl #0
	add x1, x28, x1
	movz x2, #50176, lsl #0
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #9216, lsl #0
	add x1, x28, x1
	movz x2, #41984, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot5}
	cbnz x22, 217f
	add x0, x25, #352
	movz x1, #48128, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #48128, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 218f
217:
	movz x0, #48128, lsl #0
	add x0, x28, x0
	add x1, x21, #1024
	movz x2, #64, lsl #0
219:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 219b
218:
	movz x0, #49152, lsl #0
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48128, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #49152, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #34944, lsl #0
	add x0, x28, x0
	movz x1, #36864, lsl #0
	add x1, x28, x1
	movz x2, #50176, lsl #0
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #14336, lsl #0
	add x1, x28, x1
	movz x2, #41984, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot5}
	cbnz x22, 220f
	add x0, x25, #672
	movz x1, #48128, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #48128, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 221f
220:
	movz x0, #48128, lsl #0
	add x0, x28, x0
	add x1, x21, #2048
	movz x2, #64, lsl #0
222:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 222b
221:
	movz x0, #49152, lsl #0
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48128, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #49152, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #35072, lsl #0
	add x0, x28, x0
	movz x1, #37888, lsl #0
	add x1, x28, x1
	movz x2, #50176, lsl #0
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz x2, #41984, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot5}
	cbnz x22, 223f
	add x0, x25, #992
	movz x1, #48128, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #48128, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 224f
223:
	movz x0, #48128, lsl #0
	add x0, x28, x0
	add x1, x21, #3072
	movz x2, #64, lsl #0
225:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 225b
224:
	movz x0, #49152, lsl #0
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48128, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #49152, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #35200, lsl #0
	add x0, x28, x0
	movz x1, #38912, lsl #0
	add x1, x28, x1
	movz x2, #50176, lsl #0
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #24576, lsl #0
	add x1, x28, x1
	movz x2, #41984, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot5}
	cbnz x22, 226f
	add x0, x25, #1312
	movz x1, #48128, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #48128, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 227f
226:
	movz x0, #48128, lsl #0
	add x0, x28, x0
	movz x1, #4096, lsl #0
	add x1, x21, x1
	movz x2, #64, lsl #0
228:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 228b
227:
	movz x0, #49152, lsl #0
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48128, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #49152, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #35328, lsl #0
	add x0, x28, x0
	movz x1, #39936, lsl #0
	add x1, x28, x1
	movz x2, #50176, lsl #0
	add x2, x28, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	bl {vg_mldsa_usehint_pack}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #29696, lsl #0
	add x1, x28, x1
	movz x2, #41984, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_dot5}
	cbnz x22, 229f
	add x0, x25, #1632
	movz x1, #48128, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #48128, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	b 230f
229:
	movz x0, #48128, lsl #0
	add x0, x28, x0
	movz x1, #5120, lsl #0
	add x1, x21, x1
	movz x2, #64, lsl #0
231:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 231b
230:
	movz x0, #49152, lsl #0
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48128, lsl #0
	add x2, x28, x2
	bl {vg_mldsa_montgomery_product}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	movz x1, #49152, lsl #0
	add x1, x28, x1
	bl {vg_mldsa_sub}
	movz x0, #50176, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #35456, lsl #0
	add x0, x28, x0
	movz x1, #40960, lsl #0
	add x1, x28, x1
	movz x2, #50176, lsl #0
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
	movz x3, #34816, lsl #0
	add x3, x28, x3
	movz x4, #768, lsl #0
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
	movz x4, #48, lsl #0
	bl {vg_keccak_squeeze_scratch_sha3}
	add x0, x28, #1024
	add x1, x27, #0
	movz x2, #48, lsl #0
	movz x10, #0, lsl #0
232:
	ldrb w9, [x0, #0]
	ldrb w11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #1
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 232b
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
