// The functions of `src/internal/vg_mldsa87_sign_with_cache_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_with_cache_sha3:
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
	movz w1, #7168, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #5, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #10240, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #6, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #13312, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #260, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #16384, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #261, lsl #0
	movk x9, #262, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #19456, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #22528, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #516, lsl #0
	movk x9, #517, lsl #16
	movk x9, #518, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #25600, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #28672, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #773, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #31744, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #774, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #1025, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #34816, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1026, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1028, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #37888, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1029, lsl #0
	movk x9, #1030, lsl #16
	movk x9, #1280, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #40960, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #44032, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1284, lsl #0
	movk x9, #1285, lsl #16
	movk x9, #1286, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #47104, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1536, lsl #0
	movk x9, #1537, lsl #16
	movk x9, #1538, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #50176, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1539, lsl #0
	movk x9, #1540, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #53248, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1542, lsl #0
	movk x9, #1792, lsl #16
	movk x9, #1793, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #56320, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1794, lsl #0
	movk x9, #1795, lsl #16
	movk x9, #1796, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #59392, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
	movz x9, #1796, lsl #0
	movk x9, #1797, lsl #16
	movk x9, #1798, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz w1, #61440, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #56320, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_rej_ntt_poly3_sha3}
	and w24, w24, w0
20:
	cbnz w24, 21f
	b 22f
21:
	add x0, x25, #128
	add x1, x25, #224
	movz x2, #40960, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #320
	add x1, x25, #416
	movz x2, #41984, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #512
	add x1, x25, #608
	movz x2, #43008, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #704
	add x1, x25, #800
	movz x2, #44032, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #896
	add x1, x25, #992
	movz x2, #45056, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #1088
	add x1, x25, #1184
	movz x2, #46080, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #1280
	add x1, x25, #1376
	movz x2, #47104, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
	add x0, x25, #1472
	add x1, x25, #1472
	movz x2, #48128, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_small_table2}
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
	bl {vg_keccak_absorb_scratch_sha3}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #1152
	movz x4, #32, lsl #0
	bl {vg_keccak_absorb_scratch_sha3}
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x27, #0
	movz x4, #64, lsl #0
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
	add x3, x26, #960
	movz x4, #64, lsl #0
	bl {vg_keccak_squeeze_scratch_sha3}
	movz x9, #0, lsl #0
	str x9, [x26, #904]
	movz x9, #814, lsl #0
	str x9, [x26, #896]
23:
	add x10, x26, #1632
	ldr x9, [x26, #960]
	str x9, [x10, #0]
	ldr x9, [x26, #968]
	str x9, [x10, #8]
	ldr x9, [x26, #976]
	str x9, [x10, #16]
	ldr x9, [x26, #984]
	str x9, [x10, #24]
	add x10, x26, #1664
	ldr x9, [x26, #992]
	str x9, [x10, #0]
	ldr x9, [x26, #1000]
	str x9, [x10, #8]
	ldr x9, [x26, #1008]
	str x9, [x10, #16]
	ldr x9, [x26, #1016]
	str x9, [x10, #24]
	ldr x9, [x26, #904]
	add x9, x9, #0
	strb w9, [x26, #1696]
	lsr x9, x9, #8
	strb w9, [x26, #1697]
	add x10, x26, #1698
	ldr x9, [x26, #960]
	str x9, [x10, #0]
	ldr x9, [x26, #968]
	str x9, [x10, #8]
	ldr x9, [x26, #976]
	str x9, [x10, #16]
	ldr x9, [x26, #984]
	str x9, [x10, #24]
	add x10, x26, #1730
	ldr x9, [x26, #992]
	str x9, [x10, #0]
	ldr x9, [x26, #1000]
	str x9, [x10, #8]
	ldr x9, [x26, #1008]
	str x9, [x10, #16]
	ldr x9, [x26, #1016]
	str x9, [x10, #24]
	ldr x9, [x26, #904]
	add x9, x9, #1
	strb w9, [x26, #1762]
	lsr x9, x9, #8
	strb w9, [x26, #1763]
	add x0, x26, #1632
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #18432, lsl #0
	add x2, x26, x2
	movz x3, #19456, lsl #0
	add x3, x26, x3
	movz x4, #56320, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_expand_mask_pair_sha3}
	movz x0, #25600, lsl #0
	add x0, x26, x0
	movz x1, #18432, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	movz x0, #26624, lsl #0
	add x0, x26, x0
	movz x1, #19456, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	add x10, x26, #1632
	ldr x9, [x26, #960]
	str x9, [x10, #0]
	ldr x9, [x26, #968]
	str x9, [x10, #8]
	ldr x9, [x26, #976]
	str x9, [x10, #16]
	ldr x9, [x26, #984]
	str x9, [x10, #24]
	add x10, x26, #1664
	ldr x9, [x26, #992]
	str x9, [x10, #0]
	ldr x9, [x26, #1000]
	str x9, [x10, #8]
	ldr x9, [x26, #1008]
	str x9, [x10, #16]
	ldr x9, [x26, #1016]
	str x9, [x10, #24]
	ldr x9, [x26, #904]
	add x9, x9, #2
	strb w9, [x26, #1696]
	lsr x9, x9, #8
	strb w9, [x26, #1697]
	add x10, x26, #1698
	ldr x9, [x26, #960]
	str x9, [x10, #0]
	ldr x9, [x26, #968]
	str x9, [x10, #8]
	ldr x9, [x26, #976]
	str x9, [x10, #16]
	ldr x9, [x26, #984]
	str x9, [x10, #24]
	add x10, x26, #1730
	ldr x9, [x26, #992]
	str x9, [x10, #0]
	ldr x9, [x26, #1000]
	str x9, [x10, #8]
	ldr x9, [x26, #1008]
	str x9, [x10, #16]
	ldr x9, [x26, #1016]
	str x9, [x10, #24]
	ldr x9, [x26, #904]
	add x9, x9, #3
	strb w9, [x26, #1762]
	lsr x9, x9, #8
	strb w9, [x26, #1763]
	add x0, x26, #1632
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #20480, lsl #0
	add x2, x26, x2
	movz x3, #21504, lsl #0
	add x3, x26, x3
	movz x4, #56320, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_expand_mask_pair_sha3}
	movz x0, #27648, lsl #0
	add x0, x26, x0
	movz x1, #20480, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	movz x0, #28672, lsl #0
	add x0, x26, x0
	movz x1, #21504, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	add x10, x26, #1632
	ldr x9, [x26, #960]
	str x9, [x10, #0]
	ldr x9, [x26, #968]
	str x9, [x10, #8]
	ldr x9, [x26, #976]
	str x9, [x10, #16]
	ldr x9, [x26, #984]
	str x9, [x10, #24]
	add x10, x26, #1664
	ldr x9, [x26, #992]
	str x9, [x10, #0]
	ldr x9, [x26, #1000]
	str x9, [x10, #8]
	ldr x9, [x26, #1008]
	str x9, [x10, #16]
	ldr x9, [x26, #1016]
	str x9, [x10, #24]
	ldr x9, [x26, #904]
	add x9, x9, #4
	strb w9, [x26, #1696]
	lsr x9, x9, #8
	strb w9, [x26, #1697]
	add x10, x26, #1698
	ldr x9, [x26, #960]
	str x9, [x10, #0]
	ldr x9, [x26, #968]
	str x9, [x10, #8]
	ldr x9, [x26, #976]
	str x9, [x10, #16]
	ldr x9, [x26, #984]
	str x9, [x10, #24]
	add x10, x26, #1730
	ldr x9, [x26, #992]
	str x9, [x10, #0]
	ldr x9, [x26, #1000]
	str x9, [x10, #8]
	ldr x9, [x26, #1008]
	str x9, [x10, #16]
	ldr x9, [x26, #1016]
	str x9, [x10, #24]
	ldr x9, [x26, #904]
	add x9, x9, #5
	strb w9, [x26, #1762]
	lsr x9, x9, #8
	strb w9, [x26, #1763]
	add x0, x26, #1632
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #22528, lsl #0
	add x2, x26, x2
	movz x3, #23552, lsl #0
	add x3, x26, x3
	movz x4, #56320, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_expand_mask_pair_sha3}
	movz x0, #29696, lsl #0
	add x0, x26, x0
	movz x1, #22528, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #23552, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	ldr x9, [x26, #904]
	cbnz x9, 24f
	ldr x9, [x26, #904]
	add x9, x9, #6
	strb w9, [x26, #1024]
	lsr x9, x9, #8
	strb w9, [x26, #1025]
	add x0, x26, #960
	movz w1, #0, lsl #0
	movk w1, #8, lsl #16
	movz x2, #24576, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_expand_mask_poly_sha3}
	b 25f
24:
	movz x0, #24576, lsl #0
	add x0, x26, x0
	movz x1, #9216, lsl #0
	add x1, x26, x1
	movz x2, #128, lsl #0
26:
	ldr x9, [x1, #0]
	str x9, [x0, #0]
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 26b
25:
	movz x0, #31744, lsl #0
	add x0, x26, x0
	movz x1, #24576, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_ntt_lazy_from}
	cbnz x22, 27f
	movz x0, #32768, lsl #0
	add x0, x26, x0
	movz w1, #7168, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 28f
27:
	movz x0, #32768, lsl #0
	add x0, x26, x0
	add x1, x21, #1024
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
28:
	cbnz x22, 29f
	movz x0, #33792, lsl #0
	add x0, x26, x0
	movz w1, #14336, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 210f
29:
	movz x0, #33792, lsl #0
	add x0, x26, x0
	movz x1, #9216, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
210:
	cbnz x22, 211f
	movz x0, #34816, lsl #0
	add x0, x26, x0
	movz w1, #21504, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 212f
211:
	movz x0, #34816, lsl #0
	add x0, x26, x0
	movz x1, #17408, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
212:
	cbnz x22, 213f
	movz x0, #35840, lsl #0
	add x0, x26, x0
	movz w1, #28672, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 214f
213:
	movz x0, #35840, lsl #0
	add x0, x26, x0
	movz x1, #25600, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
214:
	cbnz x22, 215f
	movz x0, #36864, lsl #0
	add x0, x26, x0
	movz w1, #35840, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 216f
215:
	movz x0, #36864, lsl #0
	add x0, x26, x0
	movz x1, #33792, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
216:
	cbnz x22, 217f
	movz x0, #37888, lsl #0
	add x0, x26, x0
	movz w1, #43008, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 218f
217:
	movz x0, #37888, lsl #0
	add x0, x26, x0
	movz x1, #41984, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
218:
	cbnz x22, 219f
	movz x0, #38912, lsl #0
	add x0, x26, x0
	movz w1, #50176, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 220f
219:
	movz x0, #38912, lsl #0
	add x0, x26, x0
	movz x1, #50176, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
220:
	cbnz x22, 221f
	movz x0, #39936, lsl #0
	add x0, x26, x0
	movz w1, #57344, lsl #0
	movk w1, #1, lsl #16
	add x1, x26, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
	b 222f
221:
	movz x0, #39936, lsl #0
	add x0, x26, x0
	movz x1, #58368, lsl #0
	add x1, x21, x1
	movz x2, #25600, lsl #0
	add x2, x26, x2
	add x3, x26, #3072
	bl {vg_mldsa_dot_inverse7}
222:
	movz x0, #32768, lsl #0
	add x0, x26, x0
	add x1, x26, #2048
	bl {vg_mldsa_high_pack4}
	movz x0, #33792, lsl #0
	add x0, x26, x0
	add x1, x26, #2176
	bl {vg_mldsa_high_pack4}
	movz x0, #34816, lsl #0
	add x0, x26, x0
	add x1, x26, #2304
	bl {vg_mldsa_high_pack4}
	movz x0, #35840, lsl #0
	add x0, x26, x0
	add x1, x26, #2432
	bl {vg_mldsa_high_pack4}
	movz x0, #36864, lsl #0
	add x0, x26, x0
	add x1, x26, #2560
	bl {vg_mldsa_high_pack4}
	movz x0, #37888, lsl #0
	add x0, x26, x0
	add x1, x26, #2688
	bl {vg_mldsa_high_pack4}
	movz x0, #38912, lsl #0
	add x0, x26, x0
	add x1, x26, #2816
	bl {vg_mldsa_high_pack4}
	movz x0, #39936, lsl #0
	add x0, x26, x0
	add x1, x26, #2944
	bl {vg_mldsa_high_pack4}
	ldr x9, [x26, #904]
	add x9, x9, #13
	add x0, x27, #0
	add x1, x26, #2048
	add x2, x26, #1040
	movz x3, #6144, lsl #0
	add x3, x26, x3
	add x4, x26, #960
	add x5, x9, #0
	movz x6, #9216, lsl #0
	add x6, x26, x6
	movz x7, #9, lsl #0
	bl {vg_mldsa_commit_tail}
	add x0, x26, #1040
	movz x1, #64, lsl #0
	movz x2, #60, lsl #0
	movz x3, #5120, lsl #0
	add x3, x26, x3
	add x4, x26, #3072
	bl {vg_mldsa_sample_in_ball_sha3}
	cbnz w0, 223f
	movz x24, #0, lsl #0
	movz x9, #1, lsl #0
	str x9, [x26, #896]
	b 224f
223:
	movz x0, #5120, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	add x2, x26, #3328
	movz x3, #3976, lsl #0
	movz x4, #3, lsl #0
	bl {vg_mldsa_windows}
	movz x24, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x26, #912]
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #40960, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #18432, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 225f
	b 226f
225:
	movz x0, #19456, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 227f
	b 228f
227:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #41984, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 229f
	b 230f
229:
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 231f
	b 232f
231:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #43008, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 233f
	b 234f
233:
	movz x0, #23552, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 235f
	b 236f
235:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #44032, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #24576, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz w2, #65416, lsl #0
	movk w2, #7, lsl #16
	bl {vg_mldsa_signed_add_norm}
	and w24, w24, w0
	cbnz w24, 237f
237:
236:
234:
232:
230:
228:
226:
	cbnz w24, 238f
	ldr x9, [x26, #904]
	add x9, x9, #7
	str x9, [x26, #904]
	b 239f
238:
	movz x0, #32768, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #10240, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 240f
	b 241f
240:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #45056, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #33792, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #11264, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 242f
	b 243f
242:
	movz x0, #34816, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #12288, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 244f
	b 245f
244:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #46080, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #35840, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #13312, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 246f
	b 247f
246:
	movz x0, #36864, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #14336, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 248f
	b 249f
248:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #47104, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #37888, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #15360, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 250f
	b 251f
250:
	movz x0, #38912, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #16384, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 252f
	b 253f
252:
	movz x0, #6144, lsl #0
	add x0, x26, x0
	add x1, x26, #3072
	movz x2, #48128, lsl #0
	add x2, x26, x2
	movz x3, #30, lsl #0
	movz x4, #17, lsl #0
	add x5, x26, #3328
	bl {vg_mldsa_sum_windows2}
	movz x0, #39936, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #17408, lsl #0
	add x2, x26, x2
	movz w3, #65280, lsl #0
	movk w3, #3, lsl #16
	movz w4, #65160, lsl #0
	movk w4, #3, lsl #16
	bl {vg_mldsa_signed_sub_low_norm}
	and w24, w24, w0
	cbnz w24, 254f
254:
253:
251:
249:
247:
245:
243:
241:
	cbnz w24, 255f
	ldr x9, [x26, #904]
	add x9, x9, #7
	str x9, [x26, #904]
	b 256f
255:
	add x0, x25, #1565
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #10240, lsl #0
	add x5, x26, x5
	movz x6, #32768, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #1981
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #11264, lsl #0
	add x5, x26, x5
	movz x6, #33792, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #2397
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #12288, lsl #0
	add x5, x26, x5
	movz x6, #34816, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #2813
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #13312, lsl #0
	add x5, x26, x5
	movz x6, #35840, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #3229
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #14336, lsl #0
	add x5, x26, x5
	movz x6, #36864, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #3645
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #15360, lsl #0
	add x5, x26, x5
	movz x6, #37888, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	add x0, x25, #4061
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #16384, lsl #0
	add x5, x26, x5
	movz x6, #38912, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	movz x0, #4477, lsl #0
	add x0, x25, x0
	add x1, x26, #3072
	movz x2, #6144, lsl #0
	add x2, x26, x2
	movz x3, #60, lsl #0
	movz w4, #65280, lsl #0
	movk w4, #3, lsl #16
	movz x5, #17408, lsl #0
	add x5, x26, x5
	movz x6, #39936, lsl #0
	add x6, x26, x6
	bl {vg_mldsa_hint_t0}
	ldr x9, [x26, #912]
	add w9, w9, w0
	str x9, [x26, #912]
	lsr x0, x0, #32
	and w24, w24, w0
	ldr x9, [x26, #912]
	sub x9, x9, #76
	lsr x9, x9, #63
	and w24, w24, w9
	cbnz w24, 257f
	ldr x9, [x26, #904]
	add x9, x9, #7
	str x9, [x26, #904]
	b 258f
257:
	movz x9, #1, lsl #0
	str x9, [x26, #896]
258:
256:
239:
224:
	ldr x9, [x26, #896]
	sub x9, x9, #1
	str x9, [x26, #896]
	cbnz x9, 23b
	cbnz w24, 259f
	b 260f
259:
	movz x0, #18432, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #23552, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	movz x0, #24576, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_canonicalize_signed}
	add x0, x23, #0
	add x1, x26, #1040
	movz x2, #64, lsl #0
261:
	ldrb w9, [x1, #0]
	strb w9, [x0, #0]
	add x0, x0, #1
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 261b
	movz x0, #18432, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #64
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #704
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #20480, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #1344
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #21504, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #1984
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #22528, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #2624
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #23552, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #3264
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #24576, lsl #0
	add x0, x26, x0
	movz w1, #65535, lsl #0
	movk w1, #7, lsl #16
	movz w2, #0, lsl #0
	movk w2, #8, lsl #16
	add x3, x23, #3904
	movz x4, #640, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #10240, lsl #0
	add x0, x26, x0
	movz x1, #2048, lsl #0
	movz x2, #75, lsl #0
	movz x3, #4544, lsl #0
	add x3, x23, x3
	movz x4, #83, lsl #0
	bl {vg_mldsa_hint_bit_pack}
260:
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
