// The functions of `src/internal/vg_mldsa44_verify_with_cache.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_verify_with_cache:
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
	add x0, x27, #2336
	movz x1, #84, lsl #0
	movz x2, #80, lsl #0
	movz x3, #5120, lsl #0
	add x3, x26, x3
	movz x4, #1024, lsl #0
	bl {vg_mldsa_hint_bit_unpack}
	and w24, w24, w0
	cbnz x24, 20f
	b 21f
20:
	add x0, x27, #32
	movz x1, #576, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #1, lsl #16
	movz w3, #0, lsl #0
	movk w3, #2, lsl #16
	movz x4, #10240, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #10240, lsl #0
	add x0, x26, x0
	movz w1, #65458, lsl #0
	movk w1, #1, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #608
	movz x1, #576, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #1, lsl #16
	movz w3, #0, lsl #0
	movk w3, #2, lsl #16
	movz x4, #11264, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #11264, lsl #0
	add x0, x26, x0
	movz w1, #65458, lsl #0
	movk w1, #1, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #1184
	movz x1, #576, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #1, lsl #16
	movz w3, #0, lsl #0
	movk w3, #2, lsl #16
	movz x4, #12288, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #12288, lsl #0
	add x0, x26, x0
	movz w1, #65458, lsl #0
	movk w1, #1, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	add x0, x27, #1760
	movz x1, #576, lsl #0
	movz w2, #65535, lsl #0
	movk w2, #1, lsl #16
	movz w3, #0, lsl #0
	movk w3, #2, lsl #16
	movz x4, #13312, lsl #0
	add x4, x26, x4
	bl {vg_mldsa_bit_unpack}
	movz x0, #13312, lsl #0
	add x0, x26, x0
	movz w1, #65458, lsl #0
	movk w1, #1, lsl #16
	bl {vg_mldsa_norm_lt}
	and w24, w24, w0
	cbnz x24, 22f
	b 23f
22:
	add x0, x27, #0
	movz x1, #32, lsl #0
	movz x2, #39, lsl #0
	movz x3, #15360, lsl #0
	add x3, x26, x3
	add x4, x26, #2048
	ldr x16, [sp, #64]
	blr x16
	and w24, w24, w0
	movz x1, #15360, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x0, #10240, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #11264, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #12288, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #13312, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #0, lsl #0
	movz x1, #9216, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x0, #9216, lsl #0
	add x0, x26, x0
	movz x1, #15360, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_sub}
	movz x0, #9216, lsl #0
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
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #28672, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #3, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #28672, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #28672, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #25600, lsl #0
	add x1, x26, x1
	movz x2, #28672, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #25600, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
24:
	cbnz x22, 29f
	add x0, x25, #32
	movz x1, #15360, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #15360, lsl #0
	add x1, x26, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
	b 210f
29:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	add x1, x21, #0
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
210:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4096, lsl #0
	add x0, x26, x0
	movz x1, #5120, lsl #0
	add x1, x26, x1
	movz x2, #14336, lsl #0
	add x2, x26, x2
	movz w3, #29696, lsl #0
	movk w3, #1, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 211f
	add x0, x25, #352
	movz x1, #19456, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #19456, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
	b 212f
211:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #5120, lsl #0
	add x1, x21, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
212:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4288, lsl #0
	add x0, x26, x0
	movz x1, #6144, lsl #0
	add x1, x26, x1
	movz x2, #14336, lsl #0
	add x2, x26, x2
	movz w3, #29696, lsl #0
	movk w3, #1, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 213f
	add x0, x25, #672
	movz x1, #23552, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #23552, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #23552, lsl #0
	add x1, x26, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
	b 214f
213:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #10240, lsl #0
	add x1, x21, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
214:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4480, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	movz x2, #14336, lsl #0
	add x2, x26, x2
	movz w3, #29696, lsl #0
	movk w3, #1, lsl #16
	bl {vg_mldsa_usehint_pack}
	cbnz x22, 215f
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
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #28672, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #72]
	blr x16
	and w24, w24, w0
	cbnz w0, 216f
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
216:
	movz x9, #3, lsl #0
	strb w9, [x26, #1184]
	movz x9, #3, lsl #0
	strb w9, [x26, #1185]
	add x0, x26, #1152
	movz x1, #19456, lsl #0
	add x1, x26, x1
	add x2, x26, #2048
	ldr x16, [sp, #104]
	blr x16
	and w24, w24, w0
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	cbnz x22, 217f
	add x0, x25, #992
	movz x1, #15360, lsl #0
	add x1, x26, x1
	bl {vg_mldsa_unpack_t1}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #15360, lsl #0
	add x1, x26, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
	b 218f
217:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	movz x1, #15360, lsl #0
	add x1, x21, x1
	movz x2, #9216, lsl #0
	add x2, x26, x2
	bl {vg_mldsa_montgomery_dot5}
218:
	movz x0, #14336, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_montgomery_inv_ntt}
	movz x0, #4672, lsl #0
	add x0, x26, x0
	movz x1, #8192, lsl #0
	add x1, x26, x1
	movz x2, #14336, lsl #0
	add x2, x26, x2
	movz w3, #29696, lsl #0
	movk w3, #1, lsl #16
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
	movz x4, #768, lsl #0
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
	movz x4, #32, lsl #0
	ldr x16, [sp, #96]
	blr x16
	add x0, x26, #1024
	add x1, x27, #0
	movz x2, #32, lsl #0
	movz x10, #0, lsl #0
219:
	ldrb w9, [x0, #0]
	ldrb w11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #1
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 219b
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
