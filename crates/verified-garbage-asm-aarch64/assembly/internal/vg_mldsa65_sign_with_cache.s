// The functions of `src/internal/vg_mldsa65_sign_with_cache.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_with_cache:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #16
	ldr xzr, [sp]
	str x21, [sp, #0]
	sub sp, sp, #16
	ldr xzr, [sp]
	str x22, [sp, #0]
	add x21, x5, #0
	add x22, x6, #0
	ldr x9, [x2, #0]
	str x9, [x4, #1152]
	ldr x9, [x2, #8]
	str x9, [x4, #1160]
	ldr x9, [x2, #16]
	str x9, [x4, #1168]
	ldr x9, [x2, #24]
	str x9, [x4, #1176]
	str x23, [x4, #840]
	str x24, [x4, #848]
	str x25, [x4, #856]
	str x27, [x4, #864]
	str x30, [x4, #872]
	str x26, [x4, #880]
	add x26, x4, #0
	add x25, x0, #0
	add x27, x1, #0
	add x23, x3, #0
	movz x24, #1, lsl #0
	cbnz x22, 20f
	ldr x9, [x25, #0]
	str x9, [x26, #920]
	ldr x9, [x25, #8]
	str x9, [x26, #928]
	ldr x9, [x25, #16]
	str x9, [x26, #936]
	ldr x9, [x25, #24]
	str x9, [x26, #944]
	add x10, x26, #1408
	ldr x9, [x26, #920]
	str x9, [x10, #0]
	ldr x9, [x26, #928]
	str x9, [x10, #8]
	ldr x9, [x26, #936]
	str x9, [x10, #16]
	ldr x9, [x26, #944]
	str x9, [x10, #24]
	add x10, x26, #1442
	ldr x9, [x26, #920]
	str x9, [x10, #0]
	ldr x9, [x26, #928]
	str x9, [x10, #8]
	ldr x9, [x26, #936]
	str x9, [x10, #16]
	ldr x9, [x26, #944]
	str x9, [x10, #24]
	add x10, x26, #1476
	ldr x9, [x26, #920]
	str x9, [x10, #0]
	ldr x9, [x26, #928]
	str x9, [x10, #8]
	ldr x9, [x26, #936]
	str x9, [x10, #16]
	ldr x9, [x26, #944]
	str x9, [x10, #24]
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	movk x9, #2, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #58368, lsl #0
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #256, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #61440, lsl #0
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #257, lsl #0
	movk x9, #258, lsl #16
	movk x9, #259, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #64512, lsl #0
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #260, lsl #0
	movk x9, #512, lsl #16
	movk x9, #513, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #2048, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #514, lsl #0
	movk x9, #515, lsl #16
	movk x9, #516, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #5120, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #8192, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #1024, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #11264, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #1025, lsl #0
	movk x9, #1026, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #1028, lsl #0
	movk x9, #1280, lsl #16
	movk x9, #1281, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #17408, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
	movz x9, #1282, lsl #0
	movk x9, #1283, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #20480, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3}
	and w24, w24, w0
20:
	cbnz w24, 21f
	b 22f
21:
	add x0, x25, #128
	add x1, x25, #256
	movz x2, #32768, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table4}
	add x0, x25, #384
	add x1, x25, #512
	movz x2, #33792, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table4}
	add x0, x25, #640
	add x1, x25, #768
	movz x2, #34816, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table4}
	add x0, x25, #896
	add x1, x25, #1024
	movz x2, #35840, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table4}
	add x0, x25, #1152
	add x1, x25, #1280
	movz x2, #36864, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table4}
	add x0, x25, #1408
	add x1, x25, #1408
	movz x2, #37888, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table4}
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
	add x3, x25, #32
	movz x4, #32, lsl #0
	bl {vg_keccak_absorb_scratch}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #1152
	movz x4, #32, lsl #0
	bl {vg_keccak_absorb_scratch}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x27, #0
	movz x4, #64, lsl #0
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
	add x3, x26, #960
	movz x4, #64, lsl #0
	bl {vg_keccak_squeeze_scratch}
	movz x9, #0, lsl #0
	str x9, [x26, #904]
	movz x9, #814, lsl #0
	str x9, [x26, #896]
23:
	ldr x9, [x26, #904]
	add x9, x9, #0
	strb w9, [x26, #1024]
	lsr x9, x9, #8
	strb w9, [x26, #1025]
	add x0, x26, #960
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #16384, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_expand_mask_poly}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #16384, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	ldr x9, [x26, #904]
	add x9, x9, #1
	strb w9, [x26, #1024]
	lsr x9, x9, #8
	strb w9, [x26, #1025]
	add x0, x26, #960
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #17408, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_expand_mask_poly}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	movz x1, #17408, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	ldr x9, [x26, #904]
	add x9, x9, #2
	strb w9, [x26, #1024]
	lsr x9, x9, #8
	strb w9, [x26, #1025]
	add x0, x26, #960
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #18432, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_expand_mask_poly}
	movz x0, #23552, lsl #0
	add x0, x26, x0
	movz x1, #18432, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	ldr x9, [x26, #904]
	add x9, x9, #3
	strb w9, [x26, #1024]
	lsr x9, x9, #8
	strb w9, [x26, #1025]
	add x0, x26, #960
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #19456, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_expand_mask_poly}
	movz x0, #24576, lsl #0
	add x0, x26, x0
	movz x1, #19456, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	ldr x9, [x26, #904]
	add x9, x9, #4
	strb w9, [x26, #1024]
	lsr x9, x9, #8
	strb w9, [x26, #1025]
	add x0, x26, #960
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #20480, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_expand_mask_poly}
	movz x0, #25600, lsl #0
	add x0, x26, x0
	movz x1, #20480, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	cbnz x22, 24f
	movz x0, #26624, lsl #0
	add x0, x26, x0
	movz x1, #58368, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
	b 25f
24:
	movz x0, #26624, lsl #0
	add x0, x26, x0
	add x1, x21, #1024
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
25:
	cbnz x22, 26f
	movz x0, #27648, lsl #0
	add x0, x26, x0
	movz x1, #63488, lsl #0
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
	b 27f
26:
	movz x0, #27648, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x21, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
27:
	cbnz x22, 28f
	movz x0, #28672, lsl #0
	add x0, x26, x0
	movz w1, #3072, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
	b 29f
28:
	movz x0, #28672, lsl #0
	add x0, x26, x0
	movz x1, #13312, lsl #0
	add x1, x21, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
29:
	cbnz x22, 210f
	movz x0, #29696, lsl #0
	add x0, x26, x0
	movz w1, #8192, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
	b 211f
210:
	movz x0, #29696, lsl #0
	add x0, x26, x0
	movz x1, #19456, lsl #0
	add x1, x21, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
211:
	cbnz x22, 212f
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
	b 213f
212:
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #25600, lsl #0
	add x1, x21, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
213:
	cbnz x22, 214f
	movz x0, #31744, lsl #0
	add x0, x26, x0
	movz w1, #18432, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
	b 215f
214:
	movz x0, #31744, lsl #0
	add x0, x26, x0
	movz x1, #31744, lsl #0
	add x1, x21, x1
	movz x2, #21504, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse5}
215:
	movz x0, #26624, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_high_pack4}
	movz x0, #27648, lsl #0
	add x0, x26, x0
	add x1, x26, #2176
	bl {vg_mldsa_high_pack4}
	movz x0, #28672, lsl #0
	add x0, x26, x0
	add x1, x26, #2304
	bl {vg_mldsa_high_pack4}
	movz x0, #29696, lsl #0
	add x0, x26, x0
	add x1, x26, #2432
	bl {vg_mldsa_high_pack4}
	movz x0, #30720, lsl #0
	add x0, x26, x0
	add x1, x26, #2560
	bl {vg_mldsa_high_pack4}
	movz x0, #31744, lsl #0
	add x0, x26, x0
	add x1, x26, #2688
	bl {vg_mldsa_high_pack4}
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
	add x3, x27, #0
	movz x4, #64, lsl #0
	bl {vg_keccak_absorb_scratch}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #2048
	movz x4, #768, lsl #0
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
	add x3, x26, #1040
	movz x4, #48, lsl #0
	bl {vg_keccak_squeeze_scratch}
	add x0, x26, #1040
	movz x1, #48, lsl #0
	movz x2, #49, lsl #0
	movz x3, #5120, lsl #0
	add x3, x26, x3
	add x4, x26, #3072
	bl {vg_mldsa_sample_in_ball}
	cbnz w0, 216f
	movz x24, #0, lsl #0
	movz x9, #1, lsl #0
	str x9, [x26, #896]
	b 217f
216:
	movz x0, #5120, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	add x2, x26, #3328
	movz x3, #3900, lsl #0
	movz x4, #7, lsl #0
	bl {vg_mldsa_windows}
	movz x24, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x26, #912]
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #32768, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows4}
	movz x0, #16384, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65340, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 218f
	b 219f
218:
	movz x0, #17408, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz w2, #65340, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 220f
	b 221f
220:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #33792, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows4}
	movz x0, #18432, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65340, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 222f
	b 223f
222:
	movz x0, #19456, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz w2, #65340, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 224f
	b 225f
224:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #34816, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows4}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65340, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 226f
226:
225:
223:
221:
219:
	cbnz w24, 227f
	ldr x9, [x26, #904]
	add x9, x9, #5
	str x9, [x26, #904]
	b 228f
227:
	movz x0, #26624, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #10240, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65084, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 229f
	b 230f
229:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #35840, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows4}
	movz x0, #27648, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #11264, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65084, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 231f
	b 232f
231:
	movz x0, #28672, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #12288, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65084, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 233f
	b 234f
233:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #36864, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows4}
	movz x0, #29696, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65084, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 235f
	b 236f
235:
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #14336, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65084, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 237f
	b 238f
237:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #37888, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows4}
	movz x0, #31744, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #15360, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65084, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 239f
239:
238:
236:
234:
232:
230:
	cbnz w24, 240f
	ldr x9, [x26, #904]
	add x9, x9, #5
	str x9, [x26, #904]
	b 241f
240:
	add x0, x25, #1533
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #10240, lsl #0
	add x5, x26, x5
	movz x6, #26624, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #1949
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #11264, lsl #0
	add x5, x26, x5
	movz x6, #27648, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #2365
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #12288, lsl #0
	add x5, x26, x5
	movz x6, #28672, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #2781
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #13312, lsl #0
	add x5, x26, x5
	movz x6, #29696, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #3197
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #14336, lsl #0
	add x5, x26, x5
	movz x6, #30720, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #3613
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #49, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #15360, lsl #0
	add x5, x26, x5
	movz x6, #31744, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	ldr x9, [x26, #912]
	sub x9, x9, #56
	lsr x9, x9, #63
	and w24, w24, w9
	cbnz w24, 242f
	ldr x9, [x26, #904]
	add x9, x9, #5
	str x9, [x26, #904]
	b 243f
242:
	movz x9, #1, lsl #0
	str x9, [x26, #896]
243:
241:
228:
217:
	ldr x9, [x26, #896]
	sub x9, x9, #1
	str x9, [x26, #896]
	cbnz x9, 23b
	cbnz w24, 244f
	b 245f
244:
	movz x0, #16384, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #17408, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #18432, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	add x0, x23, #0
	add x1, x26, #1040
	movz x2, #48, lsl #0
246:
	ldrb w9, [x1, #0]
	strb w9, [x0, #0]
	add x0, x0, #1
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 246b
	movz x0, #16384, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #48
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #17408, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #688
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #18432, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #1328
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #1968
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #2608
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #10240, lsl #0
	add x0, x26, x0
	movz x1, #1536, lsl #0
	movz x2, #55, lsl #0
	add x3, x23, #3248
	movz x4, #61, lsl #0
	bl {vg_mldsa_hint_bit_pack}
245:
22:
	add x0, x24, #0
	ldr x23, [x26, #840]
	ldr x24, [x26, #848]
	ldr x25, [x26, #856]
	ldr x27, [x26, #864]
	ldr x30, [x26, #872]
	ldr x26, [x26, #880]
	ldr x22, [sp, #0]
	add sp, sp, #16
	ldr x21, [sp, #0]
	add sp, sp, #16
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
