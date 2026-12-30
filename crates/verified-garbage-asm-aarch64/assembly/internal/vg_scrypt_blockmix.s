// The functions of `src/internal/vg_scrypt_blockmix.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_scrypt_blockmix:
	str x19, [x4, #64]
	str x20, [x4, #72]
	str x21, [x4, #80]
	str x23, [x4, #88]
	str x24, [x4, #96]
	str x22, [x4, #104]
	add x23, x1, #0
	add x19, x0, #0
	add x20, x2, #0
	add x22, x4, #0
	lsl x9, x1, #6
	add x21, x2, x9
	lsl x9, x1, #7
	add x24, x0, x9
	sub x24, x24, #64
	ldr w2, [x24, #0]
	ldr w3, [x24, #4]
	ldr w4, [x24, #8]
	ldr w5, [x24, #12]
	ldr w6, [x24, #16]
	ldr w7, [x24, #20]
	ldr w8, [x24, #24]
	ldr w9, [x24, #28]
	ldr w10, [x24, #32]
	ldr w11, [x24, #36]
	ldr w12, [x24, #40]
	ldr w13, [x24, #44]
	ldr w14, [x24, #48]
	ldr w15, [x24, #52]
	ldr w16, [x24, #56]
	ldr w17, [x24, #60]
20:
	ldr w1, [x19, #0]
	eor w2, w2, w1
	str w2, [x20, #0]
	ldr w1, [x19, #4]
	eor w3, w3, w1
	str w3, [x20, #4]
	ldr w1, [x19, #8]
	eor w4, w4, w1
	str w4, [x20, #8]
	ldr w1, [x19, #12]
	eor w5, w5, w1
	str w5, [x20, #12]
	ldr w1, [x19, #16]
	eor w6, w6, w1
	str w6, [x20, #16]
	ldr w1, [x19, #20]
	eor w7, w7, w1
	str w7, [x20, #20]
	ldr w1, [x19, #24]
	eor w8, w8, w1
	str w8, [x20, #24]
	ldr w1, [x19, #28]
	eor w9, w9, w1
	str w9, [x20, #28]
	ldr w1, [x19, #32]
	eor w10, w10, w1
	str w10, [x20, #32]
	ldr w1, [x19, #36]
	eor w11, w11, w1
	str w11, [x20, #36]
	ldr w1, [x19, #40]
	eor w12, w12, w1
	str w12, [x20, #40]
	ldr w1, [x19, #44]
	eor w13, w13, w1
	str w13, [x20, #44]
	ldr w1, [x19, #48]
	eor w14, w14, w1
	str w14, [x20, #48]
	ldr w1, [x19, #52]
	eor w15, w15, w1
	str w15, [x20, #52]
	ldr w1, [x19, #56]
	eor w16, w16, w1
	str w16, [x20, #56]
	ldr w1, [x19, #60]
	eor w17, w17, w1
	str w17, [x20, #60]
	movz x0, #4, lsl #0
21:
	add w1, w2, w14
	eor w6, w6, w1, ror #25
	add w1, w6, w2
	eor w10, w10, w1, ror #23
	add w1, w10, w6
	eor w14, w14, w1, ror #19
	add w1, w14, w10
	eor w2, w2, w1, ror #14
	add w1, w7, w3
	eor w11, w11, w1, ror #25
	add w1, w11, w7
	eor w15, w15, w1, ror #23
	add w1, w15, w11
	eor w3, w3, w1, ror #19
	add w1, w3, w15
	eor w7, w7, w1, ror #14
	add w1, w12, w8
	eor w16, w16, w1, ror #25
	add w1, w16, w12
	eor w4, w4, w1, ror #23
	add w1, w4, w16
	eor w8, w8, w1, ror #19
	add w1, w8, w4
	eor w12, w12, w1, ror #14
	add w1, w17, w13
	eor w5, w5, w1, ror #25
	add w1, w5, w17
	eor w9, w9, w1, ror #23
	add w1, w9, w5
	eor w13, w13, w1, ror #19
	add w1, w13, w9
	eor w17, w17, w1, ror #14
	add w1, w2, w5
	eor w3, w3, w1, ror #25
	add w1, w3, w2
	eor w4, w4, w1, ror #23
	add w1, w4, w3
	eor w5, w5, w1, ror #19
	add w1, w5, w4
	eor w2, w2, w1, ror #14
	add w1, w7, w6
	eor w8, w8, w1, ror #25
	add w1, w8, w7
	eor w9, w9, w1, ror #23
	add w1, w9, w8
	eor w6, w6, w1, ror #19
	add w1, w6, w9
	eor w7, w7, w1, ror #14
	add w1, w12, w11
	eor w13, w13, w1, ror #25
	add w1, w13, w12
	eor w10, w10, w1, ror #23
	add w1, w10, w13
	eor w11, w11, w1, ror #19
	add w1, w11, w10
	eor w12, w12, w1, ror #14
	add w1, w17, w16
	eor w14, w14, w1, ror #25
	add w1, w14, w17
	eor w15, w15, w1, ror #23
	add w1, w15, w14
	eor w16, w16, w1, ror #19
	add w1, w16, w15
	eor w17, w17, w1, ror #14
	sub x0, x0, #1
	cbnz x0, 21b
	ldr w1, [x20, #0]
	add w2, w2, w1
	str w2, [x20, #0]
	ldr w1, [x20, #4]
	add w3, w3, w1
	str w3, [x20, #4]
	ldr w1, [x20, #8]
	add w4, w4, w1
	str w4, [x20, #8]
	ldr w1, [x20, #12]
	add w5, w5, w1
	str w5, [x20, #12]
	ldr w1, [x20, #16]
	add w6, w6, w1
	str w6, [x20, #16]
	ldr w1, [x20, #20]
	add w7, w7, w1
	str w7, [x20, #20]
	ldr w1, [x20, #24]
	add w8, w8, w1
	str w8, [x20, #24]
	ldr w1, [x20, #28]
	add w9, w9, w1
	str w9, [x20, #28]
	ldr w1, [x20, #32]
	add w10, w10, w1
	str w10, [x20, #32]
	ldr w1, [x20, #36]
	add w11, w11, w1
	str w11, [x20, #36]
	ldr w1, [x20, #40]
	add w12, w12, w1
	str w12, [x20, #40]
	ldr w1, [x20, #44]
	add w13, w13, w1
	str w13, [x20, #44]
	ldr w1, [x20, #48]
	add w14, w14, w1
	str w14, [x20, #48]
	ldr w1, [x20, #52]
	add w15, w15, w1
	str w15, [x20, #52]
	ldr w1, [x20, #56]
	add w16, w16, w1
	str w16, [x20, #56]
	ldr w1, [x20, #60]
	add w17, w17, w1
	str w17, [x20, #60]
	add x19, x19, #64
	ldr w1, [x19, #0]
	eor w2, w2, w1
	str w2, [x21, #0]
	ldr w1, [x19, #4]
	eor w3, w3, w1
	str w3, [x21, #4]
	ldr w1, [x19, #8]
	eor w4, w4, w1
	str w4, [x21, #8]
	ldr w1, [x19, #12]
	eor w5, w5, w1
	str w5, [x21, #12]
	ldr w1, [x19, #16]
	eor w6, w6, w1
	str w6, [x21, #16]
	ldr w1, [x19, #20]
	eor w7, w7, w1
	str w7, [x21, #20]
	ldr w1, [x19, #24]
	eor w8, w8, w1
	str w8, [x21, #24]
	ldr w1, [x19, #28]
	eor w9, w9, w1
	str w9, [x21, #28]
	ldr w1, [x19, #32]
	eor w10, w10, w1
	str w10, [x21, #32]
	ldr w1, [x19, #36]
	eor w11, w11, w1
	str w11, [x21, #36]
	ldr w1, [x19, #40]
	eor w12, w12, w1
	str w12, [x21, #40]
	ldr w1, [x19, #44]
	eor w13, w13, w1
	str w13, [x21, #44]
	ldr w1, [x19, #48]
	eor w14, w14, w1
	str w14, [x21, #48]
	ldr w1, [x19, #52]
	eor w15, w15, w1
	str w15, [x21, #52]
	ldr w1, [x19, #56]
	eor w16, w16, w1
	str w16, [x21, #56]
	ldr w1, [x19, #60]
	eor w17, w17, w1
	str w17, [x21, #60]
	movz x0, #4, lsl #0
22:
	add w1, w2, w14
	eor w6, w6, w1, ror #25
	add w1, w6, w2
	eor w10, w10, w1, ror #23
	add w1, w10, w6
	eor w14, w14, w1, ror #19
	add w1, w14, w10
	eor w2, w2, w1, ror #14
	add w1, w7, w3
	eor w11, w11, w1, ror #25
	add w1, w11, w7
	eor w15, w15, w1, ror #23
	add w1, w15, w11
	eor w3, w3, w1, ror #19
	add w1, w3, w15
	eor w7, w7, w1, ror #14
	add w1, w12, w8
	eor w16, w16, w1, ror #25
	add w1, w16, w12
	eor w4, w4, w1, ror #23
	add w1, w4, w16
	eor w8, w8, w1, ror #19
	add w1, w8, w4
	eor w12, w12, w1, ror #14
	add w1, w17, w13
	eor w5, w5, w1, ror #25
	add w1, w5, w17
	eor w9, w9, w1, ror #23
	add w1, w9, w5
	eor w13, w13, w1, ror #19
	add w1, w13, w9
	eor w17, w17, w1, ror #14
	add w1, w2, w5
	eor w3, w3, w1, ror #25
	add w1, w3, w2
	eor w4, w4, w1, ror #23
	add w1, w4, w3
	eor w5, w5, w1, ror #19
	add w1, w5, w4
	eor w2, w2, w1, ror #14
	add w1, w7, w6
	eor w8, w8, w1, ror #25
	add w1, w8, w7
	eor w9, w9, w1, ror #23
	add w1, w9, w8
	eor w6, w6, w1, ror #19
	add w1, w6, w9
	eor w7, w7, w1, ror #14
	add w1, w12, w11
	eor w13, w13, w1, ror #25
	add w1, w13, w12
	eor w10, w10, w1, ror #23
	add w1, w10, w13
	eor w11, w11, w1, ror #19
	add w1, w11, w10
	eor w12, w12, w1, ror #14
	add w1, w17, w16
	eor w14, w14, w1, ror #25
	add w1, w14, w17
	eor w15, w15, w1, ror #23
	add w1, w15, w14
	eor w16, w16, w1, ror #19
	add w1, w16, w15
	eor w17, w17, w1, ror #14
	sub x0, x0, #1
	cbnz x0, 22b
	ldr w1, [x21, #0]
	add w2, w2, w1
	str w2, [x21, #0]
	ldr w1, [x21, #4]
	add w3, w3, w1
	str w3, [x21, #4]
	ldr w1, [x21, #8]
	add w4, w4, w1
	str w4, [x21, #8]
	ldr w1, [x21, #12]
	add w5, w5, w1
	str w5, [x21, #12]
	ldr w1, [x21, #16]
	add w6, w6, w1
	str w6, [x21, #16]
	ldr w1, [x21, #20]
	add w7, w7, w1
	str w7, [x21, #20]
	ldr w1, [x21, #24]
	add w8, w8, w1
	str w8, [x21, #24]
	ldr w1, [x21, #28]
	add w9, w9, w1
	str w9, [x21, #28]
	ldr w1, [x21, #32]
	add w10, w10, w1
	str w10, [x21, #32]
	ldr w1, [x21, #36]
	add w11, w11, w1
	str w11, [x21, #36]
	ldr w1, [x21, #40]
	add w12, w12, w1
	str w12, [x21, #40]
	ldr w1, [x21, #44]
	add w13, w13, w1
	str w13, [x21, #44]
	ldr w1, [x21, #48]
	add w14, w14, w1
	str w14, [x21, #48]
	ldr w1, [x21, #52]
	add w15, w15, w1
	str w15, [x21, #52]
	ldr w1, [x21, #56]
	add w16, w16, w1
	str w16, [x21, #56]
	ldr w1, [x21, #60]
	add w17, w17, w1
	str w17, [x21, #60]
	add x24, x21, #0
	add x19, x19, #64
	add x20, x20, #64
	add x21, x21, #64
	sub x23, x23, #1
	cbnz x23, 20b
	ldr x19, [x22, #64]
	ldr x20, [x22, #72]
	ldr x21, [x22, #80]
	ldr x23, [x22, #88]
	ldr x24, [x22, #96]
	ldr x22, [x22, #104]
	ret
	.p2align 6
