// The functions of `src/internal/vg_mlkem1024_encaps_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_encaps_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x24, [x4, #30392]
	str x30, [x4, #30400]
	str x25, [x4, #30408]
	str x26, [x4, #30416]
	str x27, [x4, #30424]
	str x3, [x4, #30432]
	add x25, x0, #0
	add x26, x2, #0
	add x27, x4, #0
	movz x24, #1, lsl #0
	ldr x9, [x1, #0]
	str x9, [x27, #912]
	ldr x9, [x1, #8]
	str x9, [x27, #920]
	ldr x9, [x1, #16]
	str x9, [x27, #928]
	ldr x9, [x1, #24]
	str x9, [x27, #936]
	add x0, x27, #0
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
	ldr x9, [x25, #1536]
	str x9, [x27, #840]
	ldr x9, [x25, #1544]
	str x9, [x27, #848]
	ldr x9, [x25, #1552]
	str x9, [x27, #856]
	ldr x9, [x25, #1560]
	str x9, [x27, #864]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x25, #0
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #136
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #272
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #4248, lsl #0
	add x21, x27, x21
	movz x23, #5272, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 20f
	b 21f
20:
	bl {vg_mlkem_extra_pair_w16}
21:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #2, lsl #0
	movz x10, #3, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x25, #408
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #544
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #680
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #6296, lsl #0
	add x21, x27, x21
	movz x23, #7320, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 22f
	b 23f
22:
	bl {vg_mlkem_extra_pair_w16}
23:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #256, lsl #0
	movz x10, #257, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x25, #816
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #952
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #1088
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #8344, lsl #0
	add x21, x27, x21
	movz x23, #9368, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 24f
	b 25f
24:
	bl {vg_mlkem_extra_pair_w16}
25:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #258, lsl #0
	movz x10, #259, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x25, #1224
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x25, #1360
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	ldr x9, [x25, #1496]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x25, #1504]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x25, #1512]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x25, #1520]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x25, #1528]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x25, #1536]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x25, #1544]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x25, #1552]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x25, #1560]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldrb w9, [x27, #72]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #72]
	ldrb w9, [x27, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #135]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #10392, lsl #0
	add x21, x27, x21
	movz x23, #11416, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 26f
	b 27f
26:
	bl {vg_mlkem_extra_pair_w16}
27:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	ldr x9, [x27, #0]
	str x9, [x27, #880]
	ldr x9, [x27, #8]
	str x9, [x27, #888]
	ldr x9, [x27, #16]
	str x9, [x27, #896]
	ldr x9, [x27, #24]
	str x9, [x27, #904]
	add x0, x27, #0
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
	str x30, [x27, #800]
	add x2, x27, #912
	ldr x9, [x2, #0]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	add x2, x27, #920
	ldr x9, [x2, #0]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	add x2, x27, #928
	ldr x9, [x2, #0]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	add x2, x27, #936
	ldr x9, [x2, #0]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	add x2, x27, #880
	ldr x9, [x2, #0]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	add x2, x27, #888
	ldr x9, [x2, #0]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	add x2, x27, #896
	ldr x9, [x2, #0]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	add x2, x27, #904
	ldr x9, [x2, #0]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldrb w9, [x27, #64]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #64]
	ldrb w9, [x27, #71]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #71]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x27, #0]
	add x2, x26, #0
	str x9, [x2, #0]
	ldr x9, [x27, #8]
	add x2, x26, #8
	str x9, [x2, #0]
	ldr x9, [x27, #16]
	add x2, x26, #16
	str x9, [x2, #0]
	ldr x9, [x27, #24]
	add x2, x26, #24
	str x9, [x2, #0]
	ldr x9, [x27, #32]
	add x2, x27, #944
	str x9, [x2, #0]
	ldr x9, [x27, #40]
	add x2, x27, #952
	str x9, [x2, #0]
	ldr x9, [x27, #48]
	add x2, x27, #960
	str x9, [x2, #0]
	ldr x9, [x27, #56]
	add x2, x27, #968
	str x9, [x2, #0]
	ldr x30, [x27, #800]
	bl {vg_mlkem1024_pair_prf_840_1176_4248_944_25752_8_0_3}
	bl {vg_mlkem1024_pair_prf_840_1176_4248_944_25752_10_3_3}
	bl {vg_mlkem1024_pair_prf_840_1176_4248_944_25752_12_6_3}
	bl {vg_mlkem1024_pair_14}
	ldr x1, [x27, #30432]
	add x0, x25, #0
	bl {vg_mlkem1024_enc_rest_9}
	add x0, x24, #0
	ldr x24, [x27, #30392]
	ldr x30, [x27, #30400]
	ldr x25, [x27, #30408]
	ldr x26, [x27, #30416]
	ldr x27, [x27, #30424]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
