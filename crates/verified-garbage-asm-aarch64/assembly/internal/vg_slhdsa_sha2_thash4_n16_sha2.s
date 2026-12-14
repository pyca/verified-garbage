// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16_sha2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16_sha2:
	str x19, [x4, #880]
	str x20, [x4, #888]
	str x21, [x4, #896]
	str x22, [x4, #904]
	str x23, [x4, #912]
	str x30, [x4, #920]
	add x19, x4, #0
	add x20, x0, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x2, #46
	lsr x23, x23, #6
	ldr x9, [x20, #0]
	str x9, [x19, #640]
	ldr x9, [x20, #8]
	str x9, [x19, #648]
	movz x9, #0, lsl #0
	str x9, [x19, #656]
	str x9, [x19, #664]
	str x9, [x19, #672]
	str x9, [x19, #680]
	str x9, [x19, #688]
	str x9, [x19, #696]
	movz x9, #58983, lsl #0
	movk x9, #27145, lsl #16
	movk x9, #44677, lsl #32
	movk x9, #47975, lsl #48
	str x9, [x19, #736]
	movz x9, #62322, lsl #0
	movk x9, #15470, lsl #16
	movk x9, #62778, lsl #32
	movk x9, #42319, lsl #48
	str x9, [x19, #744]
	movz x9, #21119, lsl #0
	movk x9, #20750, lsl #16
	movk x9, #26764, lsl #32
	movk x9, #39685, lsl #48
	str x9, [x19, #752]
	movz x9, #55723, lsl #0
	movk x9, #8067, lsl #16
	movk x9, #52505, lsl #32
	movk x9, #23520, lsl #48
	str x9, [x19, #760]
	add x0, x19, #736
	add x1, x19, #640
	movz x2, #1, lsl #0
	add x3, x19, #768
	bl {vg_sha256_compress_sha2}
	movz x9, #0, lsl #0
	add x12, x19, #0
	lsl x10, x23, #3
20:
	str x9, [x12, #0]
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 20b
	add x12, x19, x22
	sub x12, x12, #26
	movz x9, #128, lsl #0
	strb w9, [x12, #0]
	lsl x12, x23, #6
	add x12, x19, x12
	sub x12, x12, #8
	add x9, x22, #38
	lsl x9, x9, #3
	rev x9, x9
	str x9, [x12, #0]
	ldr x9, [x19, #736]
	str x9, [x19, #704]
	ldr x9, [x19, #744]
	str x9, [x19, #712]
	ldr x9, [x19, #752]
	str x9, [x19, #720]
	ldr x9, [x19, #760]
	str x9, [x19, #728]
	ldrb w9, [x20, #19]
	strb w9, [x19, #0]
	ldrb w9, [x20, #24]
	strb w9, [x19, #1]
	ldrb w9, [x20, #25]
	strb w9, [x19, #2]
	ldrb w9, [x20, #26]
	strb w9, [x19, #3]
	ldrb w9, [x20, #27]
	strb w9, [x19, #4]
	ldrb w9, [x20, #28]
	strb w9, [x19, #5]
	ldrb w9, [x20, #29]
	strb w9, [x19, #6]
	ldrb w9, [x20, #30]
	strb w9, [x19, #7]
	ldrb w9, [x20, #31]
	strb w9, [x19, #8]
	ldrb w9, [x20, #35]
	strb w9, [x19, #9]
	ldrb w9, [x20, #36]
	strb w9, [x19, #10]
	ldrb w9, [x20, #37]
	strb w9, [x19, #11]
	ldrb w9, [x20, #38]
	strb w9, [x19, #12]
	ldrb w9, [x20, #39]
	strb w9, [x19, #13]
	ldrb w9, [x20, #40]
	strb w9, [x19, #14]
	ldrb w9, [x20, #41]
	strb w9, [x19, #15]
	ldrb w9, [x20, #42]
	strb w9, [x19, #16]
	ldrb w9, [x20, #43]
	strb w9, [x19, #17]
	ldrb w9, [x20, #44]
	strb w9, [x19, #18]
	ldrb w9, [x20, #45]
	strb w9, [x19, #19]
	ldrb w9, [x20, #46]
	strb w9, [x19, #20]
	ldrb w9, [x20, #47]
	strb w9, [x19, #21]
	sub x10, x22, #48
	lsr x10, x10, #3
	add x11, x20, #48
	add x12, x19, #22
21:
	ldr x9, [x11, #0]
	str x9, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 21b
	add x0, x19, #704
	add x1, x19, #0
	add x2, x23, #0
	add x3, x19, #768
	bl {vg_sha256_compress_sha2}
	ldr w9, [x19, #704]
	rev w9, w9
	str w9, [x20, #48]
	ldr w9, [x19, #708]
	rev w9, w9
	str w9, [x20, #52]
	ldr w9, [x19, #712]
	rev w9, w9
	str w9, [x20, #56]
	ldr w9, [x19, #716]
	rev w9, w9
	str w9, [x20, #60]
	add x20, x20, x21
	ldr x9, [x19, #736]
	str x9, [x19, #704]
	ldr x9, [x19, #744]
	str x9, [x19, #712]
	ldr x9, [x19, #752]
	str x9, [x19, #720]
	ldr x9, [x19, #760]
	str x9, [x19, #728]
	ldrb w9, [x20, #19]
	strb w9, [x19, #0]
	ldrb w9, [x20, #24]
	strb w9, [x19, #1]
	ldrb w9, [x20, #25]
	strb w9, [x19, #2]
	ldrb w9, [x20, #26]
	strb w9, [x19, #3]
	ldrb w9, [x20, #27]
	strb w9, [x19, #4]
	ldrb w9, [x20, #28]
	strb w9, [x19, #5]
	ldrb w9, [x20, #29]
	strb w9, [x19, #6]
	ldrb w9, [x20, #30]
	strb w9, [x19, #7]
	ldrb w9, [x20, #31]
	strb w9, [x19, #8]
	ldrb w9, [x20, #35]
	strb w9, [x19, #9]
	ldrb w9, [x20, #36]
	strb w9, [x19, #10]
	ldrb w9, [x20, #37]
	strb w9, [x19, #11]
	ldrb w9, [x20, #38]
	strb w9, [x19, #12]
	ldrb w9, [x20, #39]
	strb w9, [x19, #13]
	ldrb w9, [x20, #40]
	strb w9, [x19, #14]
	ldrb w9, [x20, #41]
	strb w9, [x19, #15]
	ldrb w9, [x20, #42]
	strb w9, [x19, #16]
	ldrb w9, [x20, #43]
	strb w9, [x19, #17]
	ldrb w9, [x20, #44]
	strb w9, [x19, #18]
	ldrb w9, [x20, #45]
	strb w9, [x19, #19]
	ldrb w9, [x20, #46]
	strb w9, [x19, #20]
	ldrb w9, [x20, #47]
	strb w9, [x19, #21]
	sub x10, x22, #48
	lsr x10, x10, #3
	add x11, x20, #48
	add x12, x19, #22
22:
	ldr x9, [x11, #0]
	str x9, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 22b
	add x0, x19, #704
	add x1, x19, #0
	add x2, x23, #0
	add x3, x19, #768
	bl {vg_sha256_compress_sha2}
	ldr w9, [x19, #704]
	rev w9, w9
	str w9, [x20, #48]
	ldr w9, [x19, #708]
	rev w9, w9
	str w9, [x20, #52]
	ldr w9, [x19, #712]
	rev w9, w9
	str w9, [x20, #56]
	ldr w9, [x19, #716]
	rev w9, w9
	str w9, [x20, #60]
	add x20, x20, x21
	ldr x9, [x19, #736]
	str x9, [x19, #704]
	ldr x9, [x19, #744]
	str x9, [x19, #712]
	ldr x9, [x19, #752]
	str x9, [x19, #720]
	ldr x9, [x19, #760]
	str x9, [x19, #728]
	ldrb w9, [x20, #19]
	strb w9, [x19, #0]
	ldrb w9, [x20, #24]
	strb w9, [x19, #1]
	ldrb w9, [x20, #25]
	strb w9, [x19, #2]
	ldrb w9, [x20, #26]
	strb w9, [x19, #3]
	ldrb w9, [x20, #27]
	strb w9, [x19, #4]
	ldrb w9, [x20, #28]
	strb w9, [x19, #5]
	ldrb w9, [x20, #29]
	strb w9, [x19, #6]
	ldrb w9, [x20, #30]
	strb w9, [x19, #7]
	ldrb w9, [x20, #31]
	strb w9, [x19, #8]
	ldrb w9, [x20, #35]
	strb w9, [x19, #9]
	ldrb w9, [x20, #36]
	strb w9, [x19, #10]
	ldrb w9, [x20, #37]
	strb w9, [x19, #11]
	ldrb w9, [x20, #38]
	strb w9, [x19, #12]
	ldrb w9, [x20, #39]
	strb w9, [x19, #13]
	ldrb w9, [x20, #40]
	strb w9, [x19, #14]
	ldrb w9, [x20, #41]
	strb w9, [x19, #15]
	ldrb w9, [x20, #42]
	strb w9, [x19, #16]
	ldrb w9, [x20, #43]
	strb w9, [x19, #17]
	ldrb w9, [x20, #44]
	strb w9, [x19, #18]
	ldrb w9, [x20, #45]
	strb w9, [x19, #19]
	ldrb w9, [x20, #46]
	strb w9, [x19, #20]
	ldrb w9, [x20, #47]
	strb w9, [x19, #21]
	sub x10, x22, #48
	lsr x10, x10, #3
	add x11, x20, #48
	add x12, x19, #22
23:
	ldr x9, [x11, #0]
	str x9, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 23b
	add x0, x19, #704
	add x1, x19, #0
	add x2, x23, #0
	add x3, x19, #768
	bl {vg_sha256_compress_sha2}
	ldr w9, [x19, #704]
	rev w9, w9
	str w9, [x20, #48]
	ldr w9, [x19, #708]
	rev w9, w9
	str w9, [x20, #52]
	ldr w9, [x19, #712]
	rev w9, w9
	str w9, [x20, #56]
	ldr w9, [x19, #716]
	rev w9, w9
	str w9, [x20, #60]
	add x20, x20, x21
	ldr x9, [x19, #736]
	str x9, [x19, #704]
	ldr x9, [x19, #744]
	str x9, [x19, #712]
	ldr x9, [x19, #752]
	str x9, [x19, #720]
	ldr x9, [x19, #760]
	str x9, [x19, #728]
	ldrb w9, [x20, #19]
	strb w9, [x19, #0]
	ldrb w9, [x20, #24]
	strb w9, [x19, #1]
	ldrb w9, [x20, #25]
	strb w9, [x19, #2]
	ldrb w9, [x20, #26]
	strb w9, [x19, #3]
	ldrb w9, [x20, #27]
	strb w9, [x19, #4]
	ldrb w9, [x20, #28]
	strb w9, [x19, #5]
	ldrb w9, [x20, #29]
	strb w9, [x19, #6]
	ldrb w9, [x20, #30]
	strb w9, [x19, #7]
	ldrb w9, [x20, #31]
	strb w9, [x19, #8]
	ldrb w9, [x20, #35]
	strb w9, [x19, #9]
	ldrb w9, [x20, #36]
	strb w9, [x19, #10]
	ldrb w9, [x20, #37]
	strb w9, [x19, #11]
	ldrb w9, [x20, #38]
	strb w9, [x19, #12]
	ldrb w9, [x20, #39]
	strb w9, [x19, #13]
	ldrb w9, [x20, #40]
	strb w9, [x19, #14]
	ldrb w9, [x20, #41]
	strb w9, [x19, #15]
	ldrb w9, [x20, #42]
	strb w9, [x19, #16]
	ldrb w9, [x20, #43]
	strb w9, [x19, #17]
	ldrb w9, [x20, #44]
	strb w9, [x19, #18]
	ldrb w9, [x20, #45]
	strb w9, [x19, #19]
	ldrb w9, [x20, #46]
	strb w9, [x19, #20]
	ldrb w9, [x20, #47]
	strb w9, [x19, #21]
	sub x10, x22, #48
	lsr x10, x10, #3
	add x11, x20, #48
	add x12, x19, #22
24:
	ldr x9, [x11, #0]
	str x9, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x10, x10, #1
	cbnz x10, 24b
	add x0, x19, #704
	add x1, x19, #0
	add x2, x23, #0
	add x3, x19, #768
	bl {vg_sha256_compress_sha2}
	ldr w9, [x19, #704]
	rev w9, w9
	str w9, [x20, #48]
	ldr w9, [x19, #708]
	rev w9, w9
	str w9, [x20, #52]
	ldr w9, [x19, #712]
	rev w9, w9
	str w9, [x20, #56]
	ldr w9, [x19, #716]
	rev w9, w9
	str w9, [x20, #60]
	add x20, x20, x21
	ldr x20, [x19, #888]
	ldr x21, [x19, #896]
	ldr x22, [x19, #904]
	ldr x23, [x19, #912]
	ldr x30, [x19, #920]
	ldr x19, [x19, #880]
	ret
	.p2align 6
